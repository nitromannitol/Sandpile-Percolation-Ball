import sys, numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap

def load(path):
    with open(path,'rb') as f:
        W=int(np.frombuffer(f.read(4),dtype=np.int32)[0])
        h=np.frombuffer(f.read(W*W),dtype=np.int8).reshape(W,W).astype(int)
        u=np.frombuffer(f.read(8*W*W),dtype=np.int64).reshape(W,W)
    return W,h,u

def image(h,u,R):
    W=h.shape[0]; c=W//2
    if R>c:
        pad=R-c; h=np.pad(h,pad,constant_values=-1); u=np.pad(u,pad); W=h.shape[0]; c=W//2
    h=h[c-R:c+R+1,c-R:c+R+1]; u=u[c-R:c+R+1,c-R:c+R+1]
    img=np.zeros(h.shape,dtype=int)          # 0: white
    inside=(h>0)|(u>0)
    img[inside]=1+np.clip(h[inside],0,3)      # 1..4: heights 0..3
    return img

Wp,hp,up=load(sys.argv[1]); Wz,hz,uz=load(sys.argv[2])
def radius(h,u):
    W=h.shape[0]; c=W//2; ys,xs=np.nonzero((h>0)|(u>0)); return int(max(abs(ys-c).max(),abs(xs-c).max()))
R=max(radius(hp,up),radius(hz,uz))+12
cmap=ListedColormap([(1,1,1,0),'#d9dde3','#9fb3c8','#4f7396','#1d3557'])
fig,axs=plt.subplots(1,2,figsize=(6.5,3.2))
for ax,(h,u) in zip(axs,[(hp,up),(hz,uz)]):
    ax.imshow(image(h,u,R),cmap=cmap,vmin=0,vmax=4,interpolation='nearest')
    ax.set_axis_off()
plt.subplots_adjust(left=0,right=1,top=1,bottom=0,wspace=0.03)
fig.savefig(sys.argv[3],dpi=600,transparent=True)
fig.savefig(sys.argv[3].replace('.pdf','.png'),dpi=150)
print('R',R)
