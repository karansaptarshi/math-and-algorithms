# Short alternative to the splitting calculation in Extraction.md

This replaces the entire splitting calculation for (1) and the residue step for (4). No fractional series, integral closure of a surface or inversion of a higher derivative is needed. The tradeoff is use of the standard theorem that the valuation of a complete discretely valued field extends uniquely to a finite extension. All extensions used in the lemma have degree at most five in this application.

**Lemma.** Let \(M\) be complete discretely valued, with \(v(M^\times)=\mathbb Z\), and let a derivation \(D\) satisfy \(v(Da)\ge v(a)\) for \(a\in M\). On a finite extension \(N/M\) of degree \(m\) strictly smaller than the residue characteristic the unique extension of \(D\) also satisfies this inequality. Characteristic zero of the residue field is allowed.

Indeed the extension is separable. The values \(v(u)-v(Du)\) for \(u\in N^\times,\ Du\ne0\) are bounded above. To see this use a fixed basis \(b_j\) and trace-dual basis \(b_j^*\). In \(u=\sum_j c_j b_j\),
\[
 v(c_j)=v(\operatorname{Tr}(b_j^*u))\ \ge\ v(u)+v(b_j^*),
\]
since all conjugates have the same valuation. Applying the product rule to this expansion proves boundedness. The values belong to \(\frac1m\mathbb Z\) by taking norms and uniqueness of the extended valuation.

If a positive maximum \(\mu\) occurs at \(u\), take \(a\in M\) with \(v(a)=-mv(u)\). The unit \(w=a u^m\) still has \(v(Dw)=-\mu\) by the product rule and the fact that \(m\) is a unit. The residue of \(w\) has a separable minimal polynomial of degree at most \(m\), by reducing the characteristic polynomial of \(w\) whose roots are units. Lift the minimal polynomial to a monic integral polynomial \(G\). Then \(v(G(w))>0\) and \(G'(w)\) is a unit. Differentiating the coefficients contributes only integral terms, so
\[
                    v(D(G(w)))=v(G'(w)Dw)=-\mu .
\]
This rules out \(G(w)=0\) and otherwise contradicts maximality of \(\mu\). The lemma follows.

**Proof of (1).** Its coefficients are rational by symmetry. For an irreducible denominator candidate \(\pi(X,Z)\), take the completion \(M\) for \(\operatorname{ord}_\pi\) and consider the individual roots in a splitting field over \(M\). When \(\pi\nmid R\) the leading coefficient of \(Q\) is a unit and all roots are integral, with \(Q_Y\) a unit at every root by the resultant. Hence \(\mathcal D y\) is integral by implicit differentiation, as is \(\mathcal D H\) by the polynomial formula for \(H\). Only the derivation of the original rational function field and its separable algebraic elements is needed in this case.

When \(\pi\mid R\), the product rule gives \(\pi\mid\mathcal D\pi\). Thus \(\mathcal D\) preserves all valuation levels on \(k(X,Z)\) and extends continuously to \(M\). For each root \(y\), use the lemma on \(M(y)/M\), of degree at most \(d\le5\). Formula (2) gives \(v(H)\ge0\), so \(v(\mathcal D H)\ge0\). This rules out every denominator and proves (1).

**Proof of (4).** At the prime \(X-x\) of a multiple matched line take the same completion, with residue field \(k(Z)\). Here \(h=A(x,Z)/(l-\lambda)\) is nonzero, and (2) shows exactly \(j\) roots \(H\), counted with multiplicities, have residue \(h\). For each of these the lemma applied to \(H-h\) gives \(v(\mathcal D H-\mathcal D h)>0\). Hence \(\mathcal D H\) has residue \(B_X(x,Z)h'(Z)\). Reducing the product (1) proves (4). The rest of the argument in Extraction.md is unchanged.
