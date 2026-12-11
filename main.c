#include "raylib.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
#include <limits.h>
#include <string.h>
#include <time.h>
#include <math.h>

#define ROWS 21
#define COLS 31
#define CELL 28

#define MAP_W (COLS * CELL)
#define MAP_H (ROWS * CELL)
#define SIDE 330

#define SCREEN_W (MAP_W + SIDE)
#define SCREEN_H 740

#define MAX_NODES (ROWS * COLS)
#define TREASURE_COUNT 5
#define BAG_CAPACITY 8
#define HEAP_SIZE 10000
#define MAX_SCORES 5
#define BENCHMARK_RUNS 40

#define PLAYER_DELAY 0.14
#define GUARD_DELAY 0.90

typedef enum {
    MENU,
    GAME,
    PAUSE,
    WIN,
    LOSE,
    LEADERBOARD,
    BENCHMARK
} Screen;

typedef struct {
    int node;
    int distance;
} HeapNode;

typedef struct {
    HeapNode data[HEAP_SIZE];
    int size;
} MinHeap;

typedef struct {
    int row, col;
    int weight, value;
    bool collected;
    bool selected;
    const char *name;
    Color color;
} Treasure;

typedef struct {
    char name[24];
    int score;
} Score;

typedef struct {
    int rows;
    int cols;
    double heapMs;
    double arrayMs;
    bool sameResults;
} BenchmarkResult;

int maze[ROWS][COLS];

Treasure treasures[TREASURE_COUNT] = {
    {0,0,2,40,false,false,"BRONZE CHEST",{190,120,55,255}},
    {0,0,5,80,false,false,"DIAMOND",{70,210,255,255}},
    {0,0,3,60,false,false,"SILVER CHEST",{190,200,220,255}},
    {0,0,4,30,false,false,"ANCIENT RELIC",{190,90,230,255}},
    {0,0,2,90,false,false,"ROYAL TREASURE",{255,205,40,255}}
};

int playerR=1, playerC=1;
int guardR=ROWS-2, guardC=1;

int bagWeight=0;
int bagValue=0;
int collectedCount=0;
int bestValue=0;

bool showInfo=false;
bool scoreRecorded=false;
bool scoreSaved=false;

char scoreMessage[40]="";

double playerTimer=0;
double guardTimer=0;

Screen screen=MENU;

Score scores[MAX_SCORES];
int scoreCount=0;

char scoreFilePath[512];

BenchmarkResult benchmarkResults[3];
bool benchmarkReady=false;

int frontierR[MAX_NODES*4];
int frontierC[MAX_NODES*4];
int frontierFromR[MAX_NODES*4];
int frontierFromC[MAX_NODES*4];
int frontierCount=0;

Color gold={245,190,65,255};
Color cream={235,220,190,255};

/* FUNCTION DECLARATIONS */

void AddScore(void);
bool SaveScores(void);
void LoadScores(void);

/* ================= BASIC FUNCTIONS ================= */

int Node(int r,int c)
{
    return r*COLS+c;
}

bool Inside(int r,int c)
{
    return r>=0 && r<ROWS && c>=0 && c<COLS;
}

bool Walkable(int r,int c)
{
    return Inside(r,c) && maze[r][c]==0;
}

/* ================= PRIM'S ALGORITHM ================= */

void AddFrontier(int fr,int fc,int tr,int tc)
{
    if(tr<=0 || tr>=ROWS-1 ||
       tc<=0 || tc>=COLS-1)
        return;

    if(maze[tr][tc]==0)
        return;

    if(frontierCount>=MAX_NODES*4)
        return;

    frontierR[frontierCount]=tr;
    frontierC[frontierCount]=tc;
    frontierFromR[frontierCount]=fr;
    frontierFromC[frontierCount]=fc;

    frontierCount++;
}

void AddNeighbors(int r,int c)
{
    AddFrontier(r,c,r-2,c);
    AddFrontier(r,c,r+2,c);
    AddFrontier(r,c,r,c-2);
    AddFrontier(r,c,r,c+2);
}

void GenerateMaze()
{
    for(int r=0;r<ROWS;r++)
        for(int c=0;c<COLS;c++)
            maze[r][c]=1;

    frontierCount=0;

    maze[1][1]=0;
    AddNeighbors(1,1);

    while(frontierCount>0)
    {
        int index=rand()%frontierCount;

        int tr=frontierR[index];
        int tc=frontierC[index];

        int fr=frontierFromR[index];
        int fc=frontierFromC[index];

        frontierCount--;

        frontierR[index]=frontierR[frontierCount];
        frontierC[index]=frontierC[frontierCount];
        frontierFromR[index]=frontierFromR[frontierCount];
        frontierFromC[index]=frontierFromC[frontierCount];

        if(maze[tr][tc]==1)
        {
            maze[tr][tc]=0;
            maze[(tr+fr)/2][(tc+fc)/2]=0;

            AddNeighbors(tr,tc);
        }
    }

    for(int i=0;i<180;i++)
    {
        int r=1+rand()%(ROWS-2);
        int c=1+rand()%(COLS-2);

        if(maze[r][c]==1)
        {
            int count=0;

            if(Walkable(r-1,c)) count++;
            if(Walkable(r+1,c)) count++;
            if(Walkable(r,c-1)) count++;
            if(Walkable(r,c+1)) count++;

            if(count>=2)
                maze[r][c]=0;
        }
    }

    int rooms[5][2]={
        {3,4},
        {3,20},
        {9,10},
        {13,3},
        {14,20}
    };

    for(int i=0;i<5;i++)
    {
        int rr=rooms[i][0];
        int cc=rooms[i][1];

        for(int r=rr;r<rr+3;r++)
            for(int c=cc;c<cc+5;c++)
                maze[r][c]=0;
    }

    for(int r=1;r<=3;r++)
        for(int c=1;c<=4;c++)
            maze[r][c]=0;

    for(int r=ROWS-5;r<ROWS-1;r++)
        for(int c=COLS-6;c<COLS-1;c++)
            maze[r][c]=0;

    maze[1][1]=0;
    maze[ROWS-2][COLS-2]=0;
}

/* ================= KNAPSACK ================= */

void Knapsack()
{
    int dp[TREASURE_COUNT+1][BAG_CAPACITY+1];

    for(int i=0;i<=TREASURE_COUNT;i++)
    {
        for(int w=0;w<=BAG_CAPACITY;w++)
        {
            if(i==0 || w==0)
                dp[i][w]=0;
            else
            {
                int wt=treasures[i-1].weight;
                int val=treasures[i-1].value;

                if(wt<=w)
                {
                    int include=val+dp[i-1][w-wt];
                    int exclude=dp[i-1][w];

                    dp[i][w]=include>exclude?
                             include:exclude;
                }
                else
                    dp[i][w]=dp[i-1][w];
            }
        }
    }

    bestValue=dp[TREASURE_COUNT][BAG_CAPACITY];

    int w=BAG_CAPACITY;

    for(int i=TREASURE_COUNT;i>0;i--)
    {
        if(dp[i][w]!=dp[i-1][w])
        {
            treasures[i-1].selected=true;
            w-=treasures[i-1].weight;
        }
        else
            treasures[i-1].selected=false;
    }
}

/* ================= TREASURE PLACEMENT ================= */

bool TreasurePositionFree(int r,int c,int index)
{
    if(!Walkable(r,c))
        return false;

    if((r==1 && c==1) ||
       (r==ROWS-2 && c==COLS-2))
        return false;

    if(abs(r-guardR)+abs(c-guardC)<4)
        return false;

    for(int i=0;i<index;i++)
    {
        if(treasures[i].row==r &&
           treasures[i].col==c)
            return false;
    }

    return true;
}

void PlaceTreasures()
{
    int weights[5];
    int values[5];

    for(int i=0;i<TREASURE_COUNT;i++)
    {
        weights[i]=1+rand()%5;
        values[i]=20+5*(rand()%17);
    }

    const char *names[5]={
        "BRONZE CHEST",
        "DIAMOND",
        "SILVER CHEST",
        "ANCIENT RELIC",
        "ROYAL TREASURE"
    };

    Color colors[5]={
        {190,120,55,255},
        {70,210,255,255},
        {190,200,220,255},
        {190,90,230,255},
        {255,205,40,255}
    };

    for(int i=0;i<TREASURE_COUNT;i++)
    {
        int r,c;
        int attempts=0;

        do
        {
            r=1+rand()%(ROWS-2);
            c=1+rand()%(COLS-2);

            attempts++;
        }
        while(!TreasurePositionFree(r,c,i) &&
              attempts<5000);

        if(attempts>=5000)
        {
            r=ROWS-3;
            c=COLS-3-i;

            while(!Walkable(r,c))
            {
                r--;

                if(r<2)
                    r=ROWS-3;
            }
        }

        treasures[i].row=r;
        treasures[i].col=c;
        treasures[i].weight=weights[i];
        treasures[i].value=values[i];
        treasures[i].name=names[i];
        treasures[i].color=colors[i];
        treasures[i].collected=false;
        treasures[i].selected=false;
    }

    Knapsack();
}

/* ================= RESET GAME ================= */

void ResetGame()
{
    GenerateMaze();

    playerR=1;
    playerC=1;

    guardR=ROWS-2;
    guardC=1;

    bagWeight=0;
    bagValue=0;
    collectedCount=0;

    scoreRecorded=false;
    scoreSaved=false;
    strcpy(scoreMessage,"");

    PlaceTreasures();

    playerTimer=GetTime();
    guardTimer=GetTime();

    showInfo=false;
}

/* ================= MIN HEAP ================= */

void SwapHeap(HeapNode *a,HeapNode *b)
{
    HeapNode t=*a;
    *a=*b;
    *b=t;
}

void HeapInsert(MinHeap *h,int node,int distance)
{
    if(h->size>=HEAP_SIZE)
        return;

    int i=h->size++;

    h->data[i].node=node;
    h->data[i].distance=distance;

    while(i>0)
    {
        int p=(i-1)/2;

        if(h->data[p].distance<=h->data[i].distance)
            break;

        SwapHeap(&h->data[p],&h->data[i]);

        i=p;
    }
}

HeapNode HeapRemove(MinHeap *h)
{
    HeapNode result=h->data[0];

    h->size--;

    if(h->size<=0)
        return result;

    h->data[0]=h->data[h->size];

    int i=0;

    while(1)
    {
        int l=2*i+1;
        int r=2*i+2;
        int smallest=i;

        if(l<h->size &&
           h->data[l].distance<h->data[smallest].distance)
            smallest=l;

        if(r<h->size &&
           h->data[r].distance<h->data[smallest].distance)
            smallest=r;

        if(smallest==i)
            break;

        SwapHeap(&h->data[i],&h->data[smallest]);

        i=smallest;
    }

    return result;
}

/* ================= DIJKSTRA MIN HEAP ================= */

void Dijkstra(int startR,int startC,
              int dist[],int parent[])
{
    bool visited[MAX_NODES]={false};

    MinHeap h;
    h.size=0;

    for(int i=0;i<MAX_NODES;i++)
    {
        dist[i]=INT_MAX;
        parent[i]=-1;
    }

    int start=Node(startR,startC);

    dist[start]=0;

    HeapInsert(&h,start,0);

    int dr[4]={-1,1,0,0};
    int dc[4]={0,0,-1,1};

    while(h.size>0)
    {
        HeapNode current=HeapRemove(&h);

        int u=current.node;

        if(visited[u])
            continue;

        visited[u]=true;

        int r=u/COLS;
        int c=u%COLS;

        for(int k=0;k<4;k++)
        {
            int nr=r+dr[k];
            int nc=c+dc[k];

            if(!Walkable(nr,nc))
                continue;

            int v=Node(nr,nc);

            if(!visited[v] &&
               dist[u]!=INT_MAX &&
               dist[u]+1<dist[v])
            {
                dist[v]=dist[u]+1;
                parent[v]=u;

                HeapInsert(&h,v,dist[v]);
            }
        }
    }
}

/* ================= DIJKSTRA ARRAY ================= */

void DijkstraArray(int startR,int startC,int dist[])
{
    bool visited[MAX_NODES]={false};

    for(int i=0;i<MAX_NODES;i++)
        dist[i]=INT_MAX;

    dist[Node(startR,startC)]=0;

    int dr[4]={-1,1,0,0};
    int dc[4]={0,0,-1,1};

    for(int step=0;step<MAX_NODES;step++)
    {
        int u=-1;
        int best=INT_MAX;

        for(int i=0;i<MAX_NODES;i++)
        {
            if(!visited[i] && dist[i]<best)
            {
                best=dist[i];
                u=i;
            }
        }

        if(u==-1)
            break;

        visited[u]=true;

        int r=u/COLS;
        int c=u%COLS;

        for(int k=0;k<4;k++)
        {
            int nr=r+dr[k];
            int nc=c+dc[k];

            if(!Walkable(nr,nc))
                continue;

            int v=Node(nr,nc);

            if(!visited[v] &&
               dist[u]!=INT_MAX &&
               dist[u]+1<dist[v])
                dist[v]=dist[u]+1;
        }
    }
}

/* ================= DIJKSTRA PERFORMANCE TEST ================= */

void DijkstraHeapForSize(int activeRows,int activeCols,int dist[])
{
    bool visited[MAX_NODES]={false};
    MinHeap h;
    h.size=0;

    for(int i=0;i<MAX_NODES;i++)
        dist[i]=INT_MAX;

    int start=Node(1,1);
    dist[start]=0;
    HeapInsert(&h,start,0);

    int dr[4]={-1,1,0,0};
    int dc[4]={0,0,-1,1};

    while(h.size>0)
    {
        HeapNode current=HeapRemove(&h);
        int u=current.node;

        if(visited[u])
            continue;

        visited[u]=true;

        int r=u/COLS;
        int c=u%COLS;

        for(int k=0;k<4;k++)
        {
            int nr=r+dr[k];
            int nc=c+dc[k];

            if(nr<0 || nr>=activeRows ||
               nc<0 || nc>=activeCols)
                continue;

            if(maze[nr][nc]!=0)
                continue;

            int v=Node(nr,nc);

            if(!visited[v] &&
               dist[u]!=INT_MAX &&
               dist[u]+1<dist[v])
            {
                dist[v]=dist[u]+1;
                HeapInsert(&h,v,dist[v]);
            }
        }
    }
}

void DijkstraArrayForSize(int activeRows,int activeCols,int dist[])
{
    bool visited[MAX_NODES]={false};

    for(int i=0;i<MAX_NODES;i++)
        dist[i]=INT_MAX;

    dist[Node(1,1)]=0;

    int dr[4]={-1,1,0,0};
    int dc[4]={0,0,-1,1};

    int total=activeRows*activeCols;

    for(int step=0;step<total;step++)
    {
        int u=-1;
        int best=INT_MAX;

        for(int r=0;r<activeRows;r++)
        {
            for(int c=0;c<activeCols;c++)
            {
                int node=Node(r,c);

                if(!visited[node] && dist[node]<best)
                {
                    best=dist[node];
                    u=node;
                }
            }
        }

        if(u==-1)
            break;

        visited[u]=true;

        int r=u/COLS;
        int c=u%COLS;

        for(int k=0;k<4;k++)
        {
            int nr=r+dr[k];
            int nc=c+dc[k];

            if(nr<0 || nr>=activeRows ||
               nc<0 || nc>=activeCols)
                continue;

            if(maze[nr][nc]!=0)
                continue;

            int v=Node(nr,nc);

            if(!visited[v] &&
               dist[u]!=INT_MAX &&
               dist[u]+1<dist[v])
                dist[v]=dist[u]+1;
        }
    }
}

void RunDijkstraBenchmark()
{
    GenerateMaze();

    const int testRows[3]={7,14,21};
    const int testCols[3]={11,21,31};

    volatile unsigned long long checksum=0;

    for(int test=0;test<3;test++)
    {
        int heapDist[MAX_NODES];
        int arrayDist[MAX_NODES];

        clock_t begin,end;

        begin=clock();

        for(int run=0;run<BENCHMARK_RUNS;run++)
        {
            DijkstraHeapForSize(
                testRows[test],testCols[test],heapDist);

            for(int n=0;n<MAX_NODES;n++)
                checksum+=(heapDist[n]==INT_MAX?0u:(unsigned int)heapDist[n]);
        }

        end=clock();

        benchmarkResults[test].heapMs=
            1000.0*(double)(end-begin)/CLOCKS_PER_SEC;

        begin=clock();

        for(int run=0;run<BENCHMARK_RUNS;run++)
        {
            DijkstraArrayForSize(
                testRows[test],testCols[test],arrayDist);

            for(int n=0;n<MAX_NODES;n++)
                checksum+=(arrayDist[n]==INT_MAX?0u:(unsigned int)arrayDist[n]);
        }

        end=clock();

        benchmarkResults[test].arrayMs=
            1000.0*(double)(end-begin)/CLOCKS_PER_SEC;

        benchmarkResults[test].rows=testRows[test];
        benchmarkResults[test].cols=testCols[test];
        benchmarkResults[test].sameResults=true;

        for(int r=0;r<testRows[test];r++)
        {
            for(int c=0;c<testCols[test];c++)
            {
                int node=Node(r,c);

                if(heapDist[node]!=arrayDist[node])
                    benchmarkResults[test].sameResults=false;
            }
        }
    }

    if(checksum==ULLONG_MAX)
        TraceLog(LOG_INFO,"Benchmark checksum reached maximum.");

    benchmarkReady=true;
}

/* ================= GUARD AI ================= */

void MoveGuard()
{
    int dist[MAX_NODES];
    int parent[MAX_NODES];

    Dijkstra(guardR,guardC,dist,parent);

    int current=Node(playerR,playerC);
    int guardNode=Node(guardR,guardC);

    if(parent[current]==-1)
        return;

    while(parent[current]!=-1 &&
          parent[current]!=guardNode)
    {
        current=parent[current];
    }

    if(parent[current]==guardNode)
    {
        guardR=current/COLS;
        guardC=current%COLS;
    }
}

/* ================= TREASURE COLLECTION ================= */

void CollectTreasure()
{
    for(int i=0;i<TREASURE_COUNT;i++)
    {
        if(!treasures[i].collected &&
           playerR==treasures[i].row &&
           playerC==treasures[i].col)
        {
            if(bagWeight+treasures[i].weight<=BAG_CAPACITY)
            {
                treasures[i].collected=true;

                bagWeight+=treasures[i].weight;
                bagValue+=treasures[i].value;

                collectedCount++;
            }
        }
    }
}

/* ================= PLAYER MOVEMENT ================= */

void MovePlayer()
{
    if(GetTime()-playerTimer<PLAYER_DELAY)
        return;

    int nr=playerR;
    int nc=playerC;

    if(IsKeyDown(KEY_W) || IsKeyDown(KEY_UP))
        nr--;

    else if(IsKeyDown(KEY_S) || IsKeyDown(KEY_DOWN))
        nr++;

    else if(IsKeyDown(KEY_A) || IsKeyDown(KEY_LEFT))
        nc--;

    else if(IsKeyDown(KEY_D) || IsKeyDown(KEY_RIGHT))
        nc++;

    else
        return;

    if(Walkable(nr,nc))
    {
        playerR=nr;
        playerC=nc;

        playerTimer=GetTime();

        CollectTreasure();
    }
}

/* ================= GAME STATE ================= */

void CheckGameState()
{
    if(playerR==guardR && playerC==guardC)
    {
        if(!scoreRecorded)
            AddScore();

        screen=LOSE;
        return;
    }

    if(playerR==ROWS-2 && playerC==COLS-2)
    {
        if(!scoreRecorded)
            AddScore();

        screen=WIN;
    }
}

/* ================= QUICK SORT ================= */

void QuickSort(Score a[],int low,int high)
{
    if(low>=high)
        return;

    int pivot=a[high].score;
    int i=low-1;

    for(int j=low;j<high;j++)
    {
        if(a[j].score>pivot)
        {
            i++;

            Score t=a[i];
            a[i]=a[j];
            a[j]=t;
        }
    }

    Score t=a[i+1];
    a[i+1]=a[high];
    a[high]=t;

    int p=i+1;

    QuickSort(a,low,p-1);
    QuickSort(a,p+1,high);
}

/* ================= SCORE FILE ================= */

void LoadScores()
{
    FILE *f=fopen(scoreFilePath,"r");

    if(!f)
    {
        /* Try working directory */
        f=fopen("scores.txt","r");

        if(f)
            snprintf(scoreFilePath,sizeof(scoreFilePath),
                     "scores.txt");
    }

    if(!f)
    {
        scoreCount=0;
        return;
    }

    scoreCount=0;

    Score temp;

    while(fscanf(f,"%23s %d",temp.name,&temp.score)==2)
    {
        if(scoreCount<MAX_SCORES)
        {
            scores[scoreCount]=temp;
            scoreCount++;
        }
        else
        {
            int lowest=0;

            for(int i=1;i<MAX_SCORES;i++)
            {
                if(scores[i].score<scores[lowest].score)
                    lowest=i;
            }

            if(temp.score>scores[lowest].score)
                scores[lowest]=temp;
        }
    }

    fclose(f);

    if(scoreCount>1)
        QuickSort(scores,0,scoreCount-1);
}

bool SaveScores()
{
    FILE *f=fopen(scoreFilePath,"w");

    if(!f)
    {
        f=fopen("scores.txt","w");

        if(!f)
            return false;

        snprintf(scoreFilePath,sizeof(scoreFilePath),
                 "scores.txt");
    }

    bool success=true;

    for(int i=0;i<scoreCount;i++)
    {
        if(fprintf(f,"%s %d\n",
                   scores[i].name,
                   scores[i].score)<0)
        {
            success=false;
            break;
        }
    }

    if(fclose(f)!=0)
        success=false;

    return success;
}

/* ================= ADD SCORE ================= */

void AddScore()
{
    if(scoreRecorded)
        return;

    /* Prevent duplicate recording */
    scoreRecorded=true;

    scoreSaved=false;

    int score=bagValue+collectedCount*20;

    bool qualifies=false;

    if(scoreCount<MAX_SCORES)
    {
        strcpy(scores[scoreCount].name,"PLAYER");
        scores[scoreCount].score=score;

        scoreCount++;

        qualifies=true;
    }
    else
    {
        int lowest=0;

        for(int i=1;i<MAX_SCORES;i++)
        {
            if(scores[i].score<scores[lowest].score)
                lowest=i;
        }

        if(score>scores[lowest].score)
        {
            strcpy(scores[lowest].name,"PLAYER");
            scores[lowest].score=score;

            qualifies=true;
        }
    }

    if(!qualifies)
    {
        strcpy(scoreMessage,"NOT IN TOP 5");
        return;
    }

    if(scoreCount>1)
        QuickSort(scores,0,scoreCount-1);

    if(SaveScores())
    {
        scoreSaved=true;
        strcpy(scoreMessage,"SCORE SAVED!");
    }
    else
    {
        strcpy(scoreMessage,"SAVE FAILED!");
    }
}

/* ================= VISUAL: FLOOR ================= */

void DrawStoneFloor(int x,int y,int r,int c)
{
    Color floor=((r+c)%2==0)
        ? (Color){150,143,125,255}
        : (Color){168,159,139,255};

    DrawRectangle(x,y,CELL,CELL,floor);

    DrawRectangleLines(x,y,CELL,CELL,
                       (Color){90,82,69,255});

    DrawLine(x+2,y+2,x+CELL-3,y+2,
             (Color){220,210,185,255});

    DrawLine(x+2,y+2,x+2,y+CELL-3,
             (Color){205,195,170,255});

    DrawLine(x+2,y+CELL-2,x+CELL-3,y+CELL-2,
             (Color){75,68,58,255});

    DrawLine(x+CELL-2,y+2,x+CELL-2,y+CELL-2,
             (Color){75,68,58,255});

    if((r+c)%3==0)
    {
        DrawLine(x+7,y+9,x+13,y+12,
                 (Color){115,105,90,255});

        DrawLine(x+17,y+18,x+22,y+20,
                 (Color){115,105,90,255});
    }
}

/* ================= VISUAL: WALL ================= */

void DrawWall(int x,int y,int r,int c)
{
    Color wall=((r+c)%2==0)
        ? (Color){34,37,45,255}
        : (Color){48,51,60,255};

    DrawRectangle(x,y,CELL,CELL,wall);

    DrawRectangle(x+1,y+1,CELL-2,6,
                  (Color){95,99,108,255});

    DrawRectangle(x+1,y+1,5,CELL-2,
                  (Color){76,80,89,255});

    DrawRectangle(x+1,y+CELL-5,CELL-2,4,
                  (Color){12,14,19,255});

    DrawRectangle(x+CELL-5,y+1,4,CELL-2,
                  (Color){15,17,22,255});

    DrawRectangleLines(x,y,CELL,CELL,
                       (Color){10,11,15,255});

    DrawLine(x+7,y+14,x+CELL-7,y+14,
             (Color){66,70,79,255});

    DrawLine(x+10,y+19,x+17,y+19,
             (Color){25,27,33,255});
}

/* ================= TORCH ================= */

void DrawTorch(int x,int y)
{
    DrawCircle(x,y,18,(Color){255,110,20,25});
    DrawCircle(x,y,12,(Color){255,135,25,50});
    DrawCircle(x,y,7,(Color){255,160,35,180});
    DrawCircle(x,y-2,4,YELLOW);
}

/* ================= DUNGEON RENDER ================= */

void DrawDungeon()
{
    for(int r=0;r<ROWS;r++)
    {
        for(int c=0;c<COLS;c++)
        {
            int x=c*CELL;
            int y=r*CELL;

            if(maze[r][c]==1)
                DrawWall(x,y,r,c);
            else
                DrawStoneFloor(x,y,r,c);
        }
    }

    for(int c=4;c<COLS-3;c+=7)
    {
        if(Walkable(2,c))
            DrawTorch(c*CELL+CELL/2,2*CELL+CELL/2);

        if(Walkable(ROWS-3,c))
            DrawTorch(c*CELL+CELL/2,
                      (ROWS-3)*CELL+CELL/2);
    }

    DrawRectangleLines(0,0,MAP_W,MAP_H,
                       (Color){190,150,85,255});
}

/* ================= EXIT ================= */

void DrawExit()
{
    int x=(COLS-2)*CELL;
    int y=(ROWS-2)*CELL;

    DrawRectangle(x+2,y+2,CELL-4,CELL-4,
                  (Color){25,110,55,255});

    DrawRectangleLines(x+2,y+2,CELL-4,CELL-4,
                       (Color){100,255,130,255});

    DrawText("E",x+8,y+3,22,WHITE);
}

/* ================= TREASURE CHEST ================= */

void DrawTreasureChest(int x,int y,Color color)
{
    DrawCircle(x+CELL/2,y+CELL/2,14,
               (Color){0,0,0,90});

    DrawRectangle(x+5,y+11,18,12,color);

    DrawRectangle(x+5,y+7,18,7,
                  (Color){255,220,135,255});

    DrawRectangleLines(x+5,y+7,18,16,
                       (Color){45,30,20,255});

    DrawRectangle(x+12,y+13,4,6,
                  (Color){255,245,160,255});
}

void DrawTreasures()
{
    for(int i=0;i<TREASURE_COUNT;i++)
    {
        if(treasures[i].collected)
            continue;

        int x=treasures[i].col*CELL;
        int y=treasures[i].row*CELL;

        DrawTreasureChest(x,y,treasures[i].color);

        DrawRectangle(x+1,y-16,26,14,
                      (Color){15,15,20,245});

        DrawText(TextFormat("T%d",i+1),
                 x+7,y-15,12,WHITE);

        DrawRectangle(x-9,y+CELL+1,47,28,
                      (Color){15,15,20,245});

        DrawText(TextFormat("%dkg",treasures[i].weight),
                 x-6,y+CELL+2,10,SKYBLUE);

        DrawText(TextFormat("$%d",treasures[i].value),
                 x-6,y+CELL+14,10,GOLD);
    }
}

/* ================= PLAYER ================= */

void DrawPlayer()
{
    int x=playerC*CELL;
    int y=playerR*CELL;

    DrawCircle(x+CELL/2,y+CELL/2,13,
               (Color){0,0,0,110});

    DrawCircle(x+CELL/2,y+CELL/2,10,
               (Color){60,155,255,255});

    DrawCircle(x+CELL/2,y+CELL/2,5,
               (Color){190,230,255,255});

    DrawCircle(x+CELL/2-3,y+CELL/2-3,2,WHITE);
}

/* ================= GUARD ================= */

void DrawGuard()
{
    int x=guardC*CELL;
    int y=guardR*CELL;

    DrawCircle(x+CELL/2,y+CELL/2,14,
               (Color){0,0,0,120});

    DrawCircle(x+CELL/2,y+CELL/2,11,
               (Color){185,35,45,255});

    DrawCircle(x+CELL/2-4,y+CELL/2-2,2,YELLOW);
    DrawCircle(x+CELL/2+4,y+CELL/2-2,2,YELLOW);
}

/* ================= SIDE PANEL ================= */

void DrawSidePanel()
{
    int x=MAP_W;

    DrawRectangle(x,0,SIDE,SCREEN_H,
                  (Color){20,22,30,255});

    DrawLine(x,0,x,SCREEN_H,gold);

    DrawText("DUNGEON HEIST",x+20,20,25,gold);
    DrawText("TREASURE HUNTER",x+22,51,14,GRAY);

    DrawLine(x+18,82,x+SIDE-18,82,
             (Color){130,100,65,255});

    DrawText("BAG STATUS",x+20,100,20,cream);

    DrawText(TextFormat("Capacity: %d kg",BAG_CAPACITY),
             x+20,137,17,WHITE);

    DrawText(TextFormat("Used: %d kg",bagWeight),
             x+20,165,17,SKYBLUE);

    DrawText(TextFormat("Remaining: %d kg",
                        BAG_CAPACITY-bagWeight),
             x+20,193,17,GREEN);

    DrawRectangle(x+20,225,270,14,
                  (Color){50,50,60,255});

    float percent=(float)bagWeight/BAG_CAPACITY;

    DrawRectangle(x+20,225,(int)(270*percent),14,
                  (Color){60,170,220,255});

    DrawText(TextFormat("Treasure Value: %d",bagValue),
             x+20,250,18,gold);

    DrawText(TextFormat("Score: %d",bagValue+collectedCount*20),
             x+20,271,16,GREEN);

    DrawLine(x+18,296,x+SIDE-18,290,
             (Color){130,100,65,255});

    DrawText("TREASURE COLLECTION",x+20,310,18,cream);

    for(int i=0;i<TREASURE_COUNT;i++)
    {
        int yy=350+i*52;

        DrawCircle(x+30,yy+9,7,treasures[i].color);

        DrawText(TextFormat("T%d - %s",i+1,treasures[i].name),
                 x+48,yy,13,WHITE);

        DrawText(TextFormat("%d kg | Value %d",
                            treasures[i].weight,
                            treasures[i].value),
                 x+48,yy+18,12,GRAY);

        if(treasures[i].collected)
            DrawText("COLLECTED",x+215,yy+4,10,GREEN);
        else if(treasures[i].selected)
            DrawText("BEST PICK",x+215,yy+4,10,gold);
        else
            DrawText("OPTION",x+235,yy+4,10,GRAY);
    }

    DrawLine(x+18,625,x+SIDE-18,625,
             (Color){130,100,65,255});

    DrawText("CONTROLS",x+20,640,16,cream);
    DrawText("WASD / ARROWS : MOVE",x+20,665,12,WHITE);
    DrawText("K : KNAPSACK DETAILS",x+20,685,12,WHITE);
    DrawText("P : PAUSE",x+20,705,12,WHITE);
}

/* ================= KNAPSACK POPUP ================= */

void DrawKnapsackPopup()
{
    if(!showInfo)
        return;

    DrawRectangle(120,130,MAP_W-240,330,
                  (Color){15,17,25,245});

    DrawRectangleLines(120,130,MAP_W-240,330,gold);

    DrawText("0-1 KNAPSACK RESULT",150,150,24,gold);

    DrawText("ITEM          WEIGHT       VALUE       STATUS",
             150,200,15,cream);

    for(int i=0;i<TREASURE_COUNT;i++)
    {
        int y=235+i*35;

        DrawText(treasures[i].name,150,y,14,WHITE);

        DrawText(TextFormat("%d kg",treasures[i].weight),
                 360,y,14,SKYBLUE);

        DrawText(TextFormat("%d",treasures[i].value),
                 470,y,14,gold);

        DrawText(treasures[i].selected?
                 "RECOMMENDED":"NOT SELECTED",
                 540,y,14,
                 treasures[i].selected?GREEN:GRAY);
    }

    DrawText(TextFormat("Bag Capacity: %d kg     Optimal Value: %d",
                        BAG_CAPACITY,bestValue),
             150,420,16,WHITE);

    DrawText("Press K to close",MAP_W-270,420,14,GRAY);
}

/* ================= GAME SCREEN ================= */

void DrawGame()
{
    ClearBackground(BLACK);

    DrawDungeon();
    DrawExit();
    DrawTreasures();
    DrawPlayer();
    DrawGuard();

    DrawRectangle(0,MAP_H,MAP_W,SCREEN_H-MAP_H,
                  (Color){20,22,30,255});

    DrawLine(0,MAP_H,MAP_W,MAP_H,gold);

    DrawText("Collect treasures and reach the green E exit before the guard catches you!",
             20,MAP_H+30,18,cream);

    DrawText("Press K to see the best treasure pick",
             20,MAP_H+65,16,GRAY);

    DrawSidePanel();
    DrawKnapsackPopup();
}

/* ================= BUTTON ================= */

void DrawButton(int x,int y,int w,int h,const char *label)
{
    Vector2 mouse=GetMousePosition();

    bool hover=CheckCollisionPointRec(
        mouse,(Rectangle){x,y,w,h});

    DrawRectangleRounded(
        (Rectangle){x,y,w,h},
        0.2f,8,
        hover?(Color){130,90,35,255}:
              (Color){65,55,50,255});

    DrawRectangleRoundedLines(
        (Rectangle){x,y,w,h},
        0.2f,8,gold);

    int tw=MeasureText(label,20);

    DrawText(label,x+(w-tw)/2,y+14,20,WHITE);
}

/* ================= MENU ================= */

void DrawMenu()
{
    ClearBackground((Color){18,20,30,255});

    DrawText("DUNGEON",SCREEN_W/2-130,120,55,gold);
    DrawText("HEIST",SCREEN_W/2-90,180,55,cream);

    DrawText("A GRAPHICAL TREASURE ESCAPE GAME",
             SCREEN_W/2-190,250,18,GRAY);

    DrawButton(SCREEN_W/2-150,330,300,52,"START GAME");
    DrawButton(SCREEN_W/2-150,400,300,52,"LEADERBOARD");
    DrawButton(SCREEN_W/2-150,470,300,52,"ALGORITHM COMPARISON");
    DrawButton(SCREEN_W/2-150,540,300,52,"EXIT");

    DrawText("Collect treasures, avoid the guard, and escape!",
             SCREEN_W/2-235,625,17,cream);
}

/* ================= PAUSE ================= */

void DrawPause()
{
    DrawGame();

    DrawRectangle(0,0,MAP_W,MAP_H,
                  (Color){0,0,0,180});

    DrawText("PAUSED",MAP_W/2-75,230,40,gold);
    DrawText("Press P to Resume",MAP_W/2-105,300,18,WHITE);
    DrawText("Press ESC for Menu",MAP_W/2-110,340,18,GRAY);
}

/* ================= WIN ================= */

void DrawWin()
{
    ClearBackground((Color){15,35,25,255});

    DrawText("YOU ESCAPED!",SCREEN_W/2-190,180,45,gold);

    DrawText(TextFormat("Treasure Value: %d",bagValue),
             SCREEN_W/2-130,270,23,WHITE);

    DrawText(TextFormat("Collected Treasures: %d",collectedCount),
             SCREEN_W/2-150,315,20,cream);

    DrawText(TextFormat("Final Score: %d",bagValue+collectedCount*20),
             SCREEN_W/2-110,355,26,gold);

    DrawText(scoreMessage,
             SCREEN_W/2-MeasureText(scoreMessage,18)/2,
             405,18,
             scoreSaved?GREEN:RED);

    DrawText("Press ENTER to play again",
             SCREEN_W/2-160,445,18,GREEN);

    DrawText("Press ESC for Menu",
             SCREEN_W/2-130,485,18,GRAY);
}

/* ================= LOSE ================= */

void DrawLose()
{
    ClearBackground((Color){35,12,20,255});

    DrawText("THE GUARD CAUGHT YOU!",
             SCREEN_W/2-260,200,38,RED);

    DrawText(TextFormat("Your Treasure Value: %d",bagValue),
             SCREEN_W/2-160,290,22,WHITE);

    DrawText(TextFormat("Final Score: %d",bagValue+collectedCount*20),
             SCREEN_W/2-110,335,26,gold);

    DrawText(scoreMessage,
             SCREEN_W/2-MeasureText(scoreMessage,18)/2,
             385,18,
             scoreSaved?GREEN:RED);

    DrawText("Press ENTER to try again",
             SCREEN_W/2-160,430,18,gold);

    DrawText("Press ESC for Menu",
             SCREEN_W/2-130,470,18,GRAY);
}

/* ================= LEADERBOARD ================= */

void DrawLeaderboard()
{
    ClearBackground((Color){18,20,30,255});

    DrawText("LEADERBOARD",
             SCREEN_W/2-160,100,40,gold);

    for(int i=0;i<scoreCount;i++)
    {
        DrawText(TextFormat("%d. %s",i+1,scores[i].name),
                 SCREEN_W/2-150,190+i*38,20,WHITE);

        DrawText(TextFormat("%d",scores[i].score),
                 SCREEN_W/2+100,190+i*38,20,gold);
    }

    if(scoreCount==0)
        DrawText("No scores yet.",SCREEN_W/2-80,220,20,GRAY);

    DrawText("Press ESC to return",
             SCREEN_W/2-120,620,18,cream);
}

/* ================= DIJKSTRA COMPARISON SCREEN ================= */

void DrawBenchmark()
{
    ClearBackground((Color){18,20,30,255});

    DrawText("DIJKSTRA PERFORMANCE COMPARISON",
             70,45,30,gold);

    DrawText("40 runs per algorithm on the same generated maze",
             72,88,17,cream);

    DrawText("MAZE SIZE",90,155,17,cream);
    DrawText("NODES",300,155,17,cream);
    DrawText("MIN-HEAP (ms)",430,155,17,cream);
    DrawText("ARRAY (ms)",650,155,17,cream);
    DrawText("CHECK",850,155,17,cream);

    for(int i=0;i<3;i++)
    {
        int y=205+i*85;

        DrawText(TextFormat("%d x %d",
                            benchmarkResults[i].rows,
                            benchmarkResults[i].cols),
                 95,y,20,WHITE);

        DrawText(TextFormat("%d",
                            benchmarkResults[i].rows*
                            benchmarkResults[i].cols),
                 315,y,20,WHITE);

        DrawText(TextFormat("%.3f",
                            benchmarkResults[i].heapMs),
                 455,y,20,SKYBLUE);

        DrawText(TextFormat("%.3f",
                            benchmarkResults[i].arrayMs),
                 675,y,20,GOLD);

        DrawText(benchmarkResults[i].sameResults?
                 "MATCH":"MISMATCH",
                 855,y,18,
                 benchmarkResults[i].sameResults?GREEN:RED);
    }

    DrawText("Note: timings depend on your computer and compiler settings.",
             90,490,16,GRAY);

    DrawText("The two algorithms solve the same active part of the maze.",
             90,520,16,GRAY);

    DrawText("Press R to run the test again",90,590,19,GREEN);
    DrawText("Press ESC to return to menu",90,630,19,cream);
}

/* ================= MAIN ================= */

int main()
{
    srand((unsigned int)time(NULL));

    SetTraceLogLevel(LOG_WARNING);

    InitWindow(SCREEN_W,SCREEN_H,"Dungeon Heist");

    SetTargetFPS(60);

    snprintf(scoreFilePath,sizeof(scoreFilePath),
             "%sscores.txt",GetApplicationDirectory());

    LoadScores();

    while(!WindowShouldClose())
    {
        /* MENU */

        if(screen==MENU)
        {
            Vector2 mouse=GetMousePosition();

            if(IsKeyPressed(KEY_ENTER))
            {
                ResetGame();
                screen=GAME;
            }

            if(IsMouseButtonPressed(MOUSE_BUTTON_LEFT))
            {
                if(CheckCollisionPointRec(
                    mouse,
                    (Rectangle){SCREEN_W/2-150,330,300,52}))
                {
                    ResetGame();
                    screen=GAME;
                }

                if(CheckCollisionPointRec(
                    mouse,
                    (Rectangle){SCREEN_W/2-150,400,300,52}))
                {
                    screen=LEADERBOARD;
                }

                if(CheckCollisionPointRec(
                    mouse,
                    (Rectangle){SCREEN_W/2-150,470,300,52}))
                {
                    RunDijkstraBenchmark();
                    screen=BENCHMARK;
                }

                if(CheckCollisionPointRec(
                    mouse,
                    (Rectangle){SCREEN_W/2-150,540,300,52}))
                {
                    break;
                }
            }
        }

        /* GAME */

        else if(screen==GAME)
        {
            if(IsKeyPressed(KEY_P))
                screen=PAUSE;

            if(IsKeyPressed(KEY_K))
                showInfo=!showInfo;

            if(IsKeyPressed(KEY_ESCAPE))
                screen=MENU;

            if(!showInfo)
            {
                MovePlayer();

                if(GetTime()-guardTimer>=GUARD_DELAY)
                {
                    MoveGuard();
                    guardTimer=GetTime();
                }

                CheckGameState();
            }
        }

        /* PAUSE */

        else if(screen==PAUSE)
        {
            if(IsKeyPressed(KEY_P))
                screen=GAME;

            if(IsKeyPressed(KEY_ESCAPE))
                screen=MENU;
        }

        /* WIN */

        else if(screen==WIN)
        {
            if(IsKeyPressed(KEY_ENTER))
            {
                ResetGame();
                screen=GAME;
            }

            if(IsKeyPressed(KEY_ESCAPE))
            {
                screen=MENU;
            }
        }

        /* LOSE */

        else if(screen==LOSE)
        {
            if(IsKeyPressed(KEY_ENTER))
            {
                ResetGame();
                screen=GAME;
            }

            if(IsKeyPressed(KEY_ESCAPE))
            {
                screen=MENU;
            }
        }

        /* LEADERBOARD */

        else if(screen==LEADERBOARD)
        {
            if(IsKeyPressed(KEY_ESCAPE))
                screen=MENU;
        }

        /* DIJKSTRA BENCHMARK */

        else if(screen==BENCHMARK)
        {
            if(IsKeyPressed(KEY_R))
                RunDijkstraBenchmark();

            if(IsKeyPressed(KEY_ESCAPE))
                screen=MENU;
        }

        /* DRAW */

        BeginDrawing();

        if(screen==MENU)
            DrawMenu();

        else if(screen==GAME)
            DrawGame();

        else if(screen==PAUSE)
            DrawPause();

        else if(screen==WIN)
            DrawWin();

        else if(screen==LOSE)
            DrawLose();

        else if(screen==LEADERBOARD)
            DrawLeaderboard();

        else if(screen==BENCHMARK)
            DrawBenchmark();

        EndDrawing();
    }

    CloseWindow();

    return 0;
}
