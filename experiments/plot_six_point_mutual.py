"""Plot the derived limiting profile. Requires Matplotlib."""
from math import expm1
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter

from six_point_mutual import intensity, peak


def draw():
    z = [k/100 for k in range(-300,301)]
    y = [-expm1(-intensity(x)) for x in z]
    top, prob = peak()
    ink, curve, accent = '#192e47', '#087876', '#b0441b'
    fig, ax = plt.subplots(figsize=(9,4.6),dpi=160)
    fig.subplots_adjust(left=.105,right=.955,top=.80,bottom=.205)
    fig.text(.065,.895,'Six targets with bounded oscillation',color=ink,
             fontsize=18,weight='bold')
    fig.text(.066,.833,'Limiting success probability at a fixed offset z',
             color='#475e72',fontsize=11)
    ax.set(xlim=(-3,3),ylim=(0,.10),xticks=range(-3,4))
    ax.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    ax.grid(axis='y',color='#d9e1e9',linewidth=.75)
    ax.set_axisbelow(True)
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0,pad=8,colors=ink,labelsize=10)
    ax.fill_between(z,y,color='#e5f5f2')
    ax.vlines(top,0,prob,colors=accent,linestyles='dashed',linewidth=1.2)
    ax.plot(z,y,color=curve,linewidth=2.6)
    ax.scatter(top,prob,color=accent,s=46,zorder=3)
    ax.annotate(f'Peak  {prob:.3%}\n$z$ = {top:.4f}',(top,prob),
                xytext=(1.23,.076),fontsize=11,color=accent,
                arrowprops=dict(arrowstyle='-',color=accent))
    ax.set_xlabel(r'Offset  $z=(n\,2^{-s}-s)/\sqrt{s}$',color=ink,labelpad=10,fontsize=11)
    fig.savefig(Path(__file__).resolve().parents[1]/'paper'/'six_point_mutual.png')
    plt.close(fig)


if __name__=='__main__':
    draw()
