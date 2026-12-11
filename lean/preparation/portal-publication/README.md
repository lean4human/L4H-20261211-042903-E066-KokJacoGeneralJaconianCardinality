# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting maximum-degree vertices in finite Jaco graphs

## Original statement

    For every positive integer parameter $a$ and every positive integer $n$, determine the number of vertices of maximum total degree in the finite Jaco digraph $J_n(a)$. Write $\mathcal J(J_n(a))$ for the set of all such vertices.
    
    The Lean target verifies the following explicit evaluation of the requested cardinality. Define $c(i)$ for positive labels $i$.
    
    $$
    \alpha=\frac{\sqrt{a^2+4}-a}{2},\qquad
    c(i)=\left\lfloor i\alpha+\frac{1}{1+\alpha}\right\rfloor,\qquad
    q=c(c(n)),\qquad D=n-q.
    $$
    
    $$
    \left|\mathcal J(J_n(a))\right|
    = 1+\min\{n,\,a q+c(q)\}-\max\left\{1,\,\left\lceil\frac{D}{a}\right\rceil\right\}.
    $$

## Source or original work

    Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, and Vivian Mukungunugwa. Characteristics of the Jaco Graph. Version one of the arXiv preprint, April 7, 2014. Third open problem at the end of Section Four, on printed page twelve and page twelve of the PDF.

## Definitions and assumptions

    The infinite Jaco digraph has vertices $v_1,v_2,\ldots$. It has an arc $v_i\to v_j$ exactly when $i<j\le (a+1)i-d^-(v_i)$, where $d^-(v_i)$ counts the arcs into $v_i$. All incoming arcs have smaller tail labels, so the rule determines the arcs in increasing order of the tail label.
    
    The finite graph $J_n(a)$ is the induced directed subgraph on $v_1,\ldots,v_n$. Total degree is the sum of indegree and outdegree within that finite graph.
