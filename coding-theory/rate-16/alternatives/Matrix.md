# The finite-matrix proof of (1) and (4)

This is an independent replacement for the splitting calculation in Section 2 of Extraction.md and the proof of (4) in Section 4. It uses no algebraic power series, completion, extension theorem for valuations, or integral closure construction. Everything in this replacement is finite-dimensional over the rational function field. The only derivative is the first one.

Let \(E=k(X,Z)\), \(L=E[y]\) for a root of the nonlinear factor \(Q\). This is a separable field extension of degree \(d\le5\). Represent each element of \(L\) by its \(d\times d\) multiplication matrix over \(E\). We apply derivations to field elements, not entrywise to the matrices. The norm of \(S-H-s\mathcal D H\) is (1).

## A matrix order

For an irreducible polynomial \(\pi\in k[X,Z]\), let \(v\) denote the exponent of \(\pi\) in a rational function. Its local ring \(R_\pi=\{a:v(a)\ge0\}\) is a discrete valuation ring, directly by unique factorization. For a matrix \(u\) with characteristic polynomial \(T^d+\sum_{j=1}^d c_jT^{d-j}\), put
\[
                  w(u)=\min_{j\ge1}v(c_j)/j,\qquad v(0)=+\infty .
\]
For nonzero field elements this is finite since the determinant is nonzero. For commuting matrices,
\[
 \begin{split}
       w(u+v_0)&\ge\min(w(u),w(v_0)),\\
       w(uv_0)&\ge w(u)+w(v_0),\\
       w(au)&=v(a)+w(u)\qquad(a\in E^\times).
 \end{split}                                                        \tag{5}
\]
Only finite orders are needed in the product inequality. Here are details of the elementary rescaling used to see these facts.

Put \(M=d!\). If needed to make the orders integral, use the formal scalar \(t\) with \(t^M=\pi\). The ring \(E[t]/(t^M-\pi)\) is a field by Eisenstein, and
\[
  \nu\left(\sum_{i=0}^{M-1} a_i t^i\right)=
                \min_i(v(a_i)+i/M)
\]
is an order function by direct multiplication, since the least term is unique in each factor. Its nonnegative ring is again a discrete valuation ring with uniformizer \(t\) and the same residue field. No scalar extension of the field \(L\) is being presumed to be a field. We only rescale matrices.

Matrices with nonnegative \(w\) have all their characteristic coefficients in the local ring. Any finite commuting collection of these matrices can simultaneously be put over the local ring by changing basis. Indeed take the lattice generated from the standard basis by all products of powers of these matrices, each exponent between zero and \(d-1\). Cayley–Hamilton makes it stable, and it is free of rank \(d\) by the elementary module theorem over a principal ideal domain. Hence sums and products have nonnegative \(w\). Rescale the two matrices by powers of \(t\) to obtain (5), using a common scaling by the lesser order for addition and individual scalings for multiplication. A matrix with nonnegative \(w\) has positive \(w\) exactly when its reduction in a stable basis is nilpotent. It has inverse of nonnegative \(w\) if its reduced determinant is nonzero. Consequently multiplication by such an invertible commuting matrix preserves \(w\), by (5) in both directions. The order of a sum of two commuting matrices of unequal orders equals the lesser by subtraction.

## A derivation lemma

Suppose \(\pi\mid\mathcal D\pi\), so \(v(\mathcal D a)\ge v(a)\) on \(E\) by the product rule. We prove
\[
                     w(\mathcal D u)\ge w(u)\quad (u\in L).          \tag{6}
\]
No derivation will be applied to the rescaling variable \(t\).

The losses \(w(u)-w(\mathcal D u)\) for nonzero \(u,\mathcal D u\) are bounded above. In a fixed basis \(b_j\) of \(L/E\) use the trace-dual basis \(b_j^*\) supplied by separability. The coordinate \(a_j=\operatorname{Tr}(b_j^*u)\) satisfies
\[
        v(a_j)\ge w(b_j^*u)\ge w(b_j^*)+w(u)
\]
by the first characteristic coefficient and (5). Apply the product rule to \(u=\sum a_j b_j\) and use (5). This gives the asserted bound depending only on the two bases and the derivatives of the \(b_j\).

If a positive loss occurred, there would be a positive maximum because orders lie in \(\frac1M\mathbb Z\). Choose \(u\) attaining it, put \(r=Mw(u)\in\mathbb Z\), and write
\[
                A_0=\pi^{-r}u^M,\qquad U=t^{-r}u .
\]
The latter is just a rescaled matrix of order zero. We have \(A_0=U^M\), so \(A_0\in L\) has nonnegative order and a nonnilpotent reduction. Take a polynomial \(G\) with coefficients in \(R_\pi\) lifting the monic polynomial whose roots are the distinct nonzero eigenvalues of the reduction of \(A_0\), each once. This polynomial is defined over the residue field since every factor of a degree-\(d\) polynomial is separable when irreducible, as the residue characteristic exceeds \(d\). In particular \(G(0)\) is a unit.

Now put \(b=uG(A_0)\). In a stable basis for \(U\), every eigenvalue \(\lambda\) of its reduction satisfies
\[
                      \lambda \bar G(\lambda^M)=0 .
\]
Thus \(t^{-r}b=UG(U^M)\) has nilpotent reduction and \(w(b)>w(u)\). Conversely the matrix
\[
                         J=G(A_0)+M A_0G'(A_0)
\]
has invertible reduction. At a zero eigenvalue of \(A_0\) its value is \(\bar G(0)\ne0\), and at a nonzero eigenvalue \(v_0\) it is \(M v_0\bar G'(v_0)\ne0\), using \(65537\nmid M\).

Differentiate the identity for \(b\) in \(L\), writing \(\mathcal D_{\rm coeff}\) for coefficient differentiation of \(G\). The result is
\[
 \mathcal D b
   =J\mathcal D u+
     u\left((\mathcal D_{\rm coeff}G)(A_0)
         -r\frac{\mathcal D\pi}{\pi}A_0G'(A_0)\right).
\]
The second term has order at least \(w(u)\). The first has order \(w(\mathcal D u)<w(u)\). Hence \(\mathcal D b\ne0\) and \(w(\mathcal D b)=w(\mathcal D u)\). In particular \(b\ne0\), and its loss is strictly larger than the maximum. This contradiction proves (6).

## Two applications

**Polynomiality in (1).** At any \(\pi\mid R=\operatorname{Res}_Y(Q,Q_Y)\), the choice \(B=\operatorname{rad}(R)\) gives \(\pi\mid\mathcal D\pi\). Equation (2) gives \(w(H)\ge0\) by its characteristic polynomial. By (6) also \(w(\mathcal D H)\ge0\). A common stable basis shows the determinant (1) has coefficients in \(R_\pi\).

When \(\pi\nmid R\), the leading coefficient of \(Q\) in \(Y\) is a unit, and \(y\) has an integral multiplication matrix in the power basis. The resultant identity makes \(Q_Y(y)\) invertible there over \(R_\pi\). Thus \(\mathcal D y\), and then \(H,\mathcal D H\), also have matrices over the local ring. No prime can occur in the denominator of any coefficient of (1), which proves polynomiality.

**Site test in (4).** For \(\pi=X-x\) at a multiple matched line, put \(H,\mathcal D H\) over the local ring in a common stable basis, and triangularize their commuting reductions over an algebraic closure of the residue field \(k(Z)\). Equation (2) shows that exactly \(j\) diagonal entries of the reduced \(H\) equal \(h=A(x,Z)/(l-\lambda)\). Let \(P\in R_\pi[T]\) lift the squarefree part of that reduced characteristic polynomial, now including a zero root if present. The reduction of \(P(H)\) is nilpotent, so \(w(P(H))>0\). By (6), \(\mathcal D(P(H))\) also has nilpotent reduction. Since
\[
           \mathcal D(P(H))=(\mathcal D_{\rm coeff}P)(H)+P'(H)\mathcal D H ,
\]
on each diagonal slot with reduced \(H\) equal to \(h\), the corresponding entry \(b_0\) of reduced \(\mathcal D H\) satisfies
\[
             0=(B_X(x,Z)\,\partial_Z\bar P)(h)+\bar P'(h)b_0 .
\]
Indeed the derivation on the residue field is \(B_X(x,Z)\partial_Z\) since \(B_Z(x,Z)=0\). Differentiating \(\bar P(h)=0\) in \(Z\) and using the simple root gives \(b_0=B_X(x,Z)h'\). Triangularization now proves (4) by multiplying diagonal entries. This argument does not require the reduced matrices to be diagonalizable.
