"""Plot the analytic profiles and the decay of their maxima (Matplotlib)."""
from math import exp, expm1, pi
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter

from marked_cycles import NORMAL, peak


def profile(k,z):
    m = (2*k-1)*((1 << k)-1)
    return -expm1(-exp(-k*z*z)*NORMAL.cdf(z)**m/(2*pi)**k)


def draw():
    ink,muted = '#192e47','#475e72'
    colors = ['#007574','#b0491a','#6252a0']
    fig, ax = plt.subplots(1,3,figsize=(11,4.3),dpi=160)
    fig.subplots_adjust(left=.078,right=.98,top=.65,bottom=.21,wspace=.38)
    fig.text(.04,.88,'Oscillation peaks for three fixed targets',color=ink,
             weight='bold',fontsize=19)
    fig.text(.041,.797,'Limiting success probability by critical offset. Each panel uses a different vertical scale.',
             fontsize=11,color=muted)
    zz = [j/100 for j in range(-250,301)]
    for k,axis in enumerate(ax,1):
        z,p = peak(k)
        values = [profile(k,x) for x in zz]
        assert all(u<=p+1e-14 for u in values)
        color = colors[k-1]
        axis.set_xlim(-2.5,3)
        axis.set_xticks([-2,-1,0,1,2,3])
        step = [0.02,.0002,2e-7][k-1]
        axis.set_ylim(0,5*step)
        axis.set_yticks([step*i for i in range(6)])
        axis.yaxis.set_major_formatter(PercentFormatter(1,decimals=[0,2,5][k-1]))
        axis.set_axisbelow(True)
        axis.grid(axis='y',color='#dce4e8',lw=.8)
        axis.spines[:].set_visible(False)
        axis.tick_params(length=0,pad=6,colors=ink,labelsize=9)
        axis.fill_between(zz,values,color=color,alpha=.10)
        axis.plot(zz,values,color=color,lw=2.2)
        axis.vlines(z,0,p,color=color,ls='--',lw=1.1)
        axis.scatter([z],[p],color=color,zorder=3,s=30)
        n=2*k*2**k+k+1
        digits = [3,5,8][k-1]
        axis.set_title(f'{n} vertices   ·   peak {100*p:.{digits}f}%',fontsize=10.5,
                       weight='bold',color=color,pad=11)
    fig.text(.5,.05,r'Offset  $z=(n\,2^{-s}-s)/\sqrt{s}$',ha='center',color=ink,fontsize=11)
    fig.savefig(Path(__file__).resolve().parents[1]/'paper'/'marked_cycle_peaks.png')
    plt.close(fig)


if __name__=='__main__':
    draw()
