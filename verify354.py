# SPDX-License-Identifier: MIT
from collections import deque
import json

def certify(m):
    # 0 is the common hub. The two arms in group i begin at 1+i.
    edges=[]; chosen={0,1}
    for i in range(m):
        v=1+i
        edges.append((0,v))
        for j in range(2):
            u,a,x,d,l=range(1+m+5*(2*i+j),1+m+5*(2*i+j)+5)
            edges.extend([(v,u),(u,a),(a,x),(x,d),(a,l)])
            chosen.update((a,x))
    n=11*m+2
    d=m+4
    edges.append((d,n-1))
    chosen.add(d)
    adj=[set() for _ in range(n)]
    for u,v in edges:adj[u].add(v);adj[v].add(u)
    def dist(root,A):
        seen={root:0};Q=deque([root])
        while Q:
            u=Q.popleft()
            for v in adj[u]&A:
                if v not in seen:seen[v]=seen[u]+1;Q.append(v)
        return seen
    V=set(range(n));ds=[dist(v,V) for v in V]
    assert len(edges)==n-1 and all(len(d)==n for d in ds)
    ecc=[max(d.values()) for d in ds]
    centers=[v for v in V if ecc[v]==min(ecc)]
    N2={v for u in V if len(adj[u])==2 for v in adj[u]}
    todo=N2.copy();comp=[]
    while todo:
        W=set(dist(min(todo),N2));comp.append(W);todo-=W
    assert all(adj[v]&chosen for v in V)
    assert len(comp)==5*m-1 and len(chosen)==4*m+3
    assert len(centers)==2 and max(ecc)==11
    # Independent exact tree DP: weight conditioned on whether parent and vertex are selected.
    order=[0];parent={0:-1};dp={}
    for v in order:
        for w in adj[v]-{parent[v]}: parent[w]=v;order.append(w)
    inf=10*n
    for v in reversed(order):
        children=adj[v]-{parent[v]}
        dp[v]=[[0]*2 for _ in range(2)]
        for b in (0,1):
            costs=[dp[w][b] for w in children]
            base=b+sum(map(min,costs))
            dp[v][1][b]=base
            dp[v][0][b]=base+min((x[1]-min(x) for x in costs),default=inf)
    gamma=min(dp[0][0])
    return dict(m=m,n=n,edges=len(edges),diameter=max(ecc),centers=centers,components=len(comp),witness=len(chosen),gamma_exact_dp=gamma)
for m in (2,3,4,5,6,10):
    print(json.dumps(certify(m)))
