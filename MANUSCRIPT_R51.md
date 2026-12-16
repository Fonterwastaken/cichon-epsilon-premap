# A split-interval inverse limit with the epsilon-premap property

R51 review draft, 16 December 2026. **Classical candidate proof; not independently refereed and not fully machine-checked.** R45 replaces the rational polygon category of R44 by a countable dense submonoid of split continuous self-maps. The aim is to simplify formalization without weakening the statement.

## Theorem (proposed)

There is a nondegenerate compact connected metric space Y containing an embedded arc such that, for every continuous surjection q:Y→X onto any nondegenerate metric continuum and every ε>0, some self-homeomorphism h of Y satisfies

sup_{z∈X} diam (q∘h)^{-1}(z) < ε.

If correct, this is a negative answer to both Lewis's epsilon-premap characterization question (2007, Question 13) and Problem 16 of Cichoń–Krupski–Omiljanowski (2008). The proof does not identify this space with any stationary tent inverse limit.

## 1. Split maps and a countable amalgamating family

Write I=[0,1] and let S be the set of all continuous f:I→I admitting a continuous right inverse s_f:I→I. Every f is onto and every section s_f is an embedding (because f∘s_f=id). In particular s_f(I) is a closed subinterval, and the restriction of f to it is a homeomorphism onto I. Conversely every such full branch provides a section. Thus both descriptions of S are equivalent. S contains id and is closed under composition, with section s_g∘s_f for f∘g.

**Amalgamation.** For f,g∈S, choose their sections and consider the paths A(t)=(t,s_g(f(t))) and B(t)=(s_f(g(t)),t) in M={(x,y):f(x)=g(y)}. They meet at A(s_f(0))=B(s_g(0)). A continuous path γ on I is obtained on the four quarters by traversing A from 0 to 1, A from 1 to s_f(0), B from s_g(0) to 0, and B from 0 to 1, with affine time changes. The meeting values agree even if an intermediate traversal is constant. Its coordinate maps u,v satisfy f∘u=g∘v. On the first quarter u(t)=4t, and on the last quarter v(t)=4t−3; hence u,v are split maps, with explicit sections t↦t/4 and t↦(t+3)/4. No openness, monotonicity of f or g as a whole, or finite critical point assumptions occur.

The compact-open topology on C(I,I) is second countable and agrees with the uniform metric. The subspace S is second countable and separable; choose a countable dense subset D. Fix one amalgamation pair (u_{f,g},v_{f,g}) for every (f,g)∈S². Define C_0=D∪{id}, and C_{n+1}=C_n∪{fg:f,g∈C_n}∪{u_{f,g},v_{f,g}:f,g∈C_n}. Each C_n is countable by induction (image of a countable Cartesian square). C=∪_n C_n is countable, contains id, is dense in S, and is closed under composition and the chosen amalgamation witnesses. This is because any two members occur together at some stage. No claim is made that C is all of S.

## 2. Universal inverse sequence and its arcs

Enumerate C by e:ℕ→C surjectively (repetitions allowed). At stage n, take (i,k)=unpair(n) using the standard pairing bijection, so i≤n. With B_i^n=b_i∘…∘b_{n−1} (identity for i=n), apply amalgamation to B_i^n and e(k), choose u,v with B_i^n∘u=e(k)∘v, and set b_n=u. Every pair (i,k) occurs, so the resulting coherent system satisfies

(E) For every i and f∈C, there are j>i and v∈C with B_i^j=f∘v.

Let Y={(x_n)∈I^ℕ:b_n(x_{n+1})=x_n}. This is closed in the compact countable product, hence compact metrizable. The sets imposing the first n relations are compact connected: they are homeomorphic to the product of I at coordinate n and freely chosen tail coordinates. Their nested intersection is nonempty and connected. All projections π_n are onto by the existence of sections of b_n. Thus Y is a nondegenerate metric continuum. Use d(x,y)=∑_{i≥0}2^{−i−1}|x_i−y_i|.

Fix one continuous section s_n of each b_n for the remainder of the proof. Define σ_m:I→Y by (σ_m(t))_i=B_i^m(t) if i≤m, and by s_{i−1}∘…∘s_m(t) if i>m. These coordinate formulas are compatible and continuous. π_mσ_m=id, so σ_m is an embedding. In particular σ_0(I) is an arc and Y is not hereditarily indecomposable; hence it is not homeomorphic to the pseudo-arc. This exclusion uses an actual nondegenerate arc, not merely a nontrivial connected subset.

For m≥l the section identities give σ_mπ_mσ_l=σ_l: below m the coordinates are forced by the bonds and above m they are obtained using the very same sections. Also d(y,σ_mπ_m(y))≤2^{−m−1}. Given ε>0, choose N with tail weight <ε/4, then δ>0 so that |π_N(x)−π_N(y)|<δ implies the first N+1 terms sum to <ε/4, using uniform continuity of the finitely many B_i^N. Consequently d(x,y)<ε/2.

## 3. Exact transport

For N,m and p∈C, apply (E) to p at N to get n_0>N and v_0 with B_N^{n_0}=p v_0. Put m_0=m. Inductively apply (E) at m_j to v_j and at n_j to w_j, obtaining

B_{m_j}^{m_{j+1}}=v_j w_j,    B_{n_j}^{n_{j+1}}=w_j v_{j+1}.

Both sequences are strictly increasing. Prescribe π_{m_j}h=v_jπ_{n_j} and π_{n_j}k=w_jπ_{m_{j+1}}. The identities imply adjacent compatibility for each prescription, and hence compatibility for all indices by composition. The prescriptions determine unique points in Y: to obtain an omitted coordinate i, apply B_i^{a_j} to any prescribed coordinate with a_j≥i. Independence of choice follows from compatibility. The resulting maps h,k are continuous because each coordinate is a continuous composite. On the indicated cofinal sequences, hk and kh are identities by the two displayed factorizations. A cofinal sequence separates points because an earlier coordinate is a function of any later one. Thus h,k are inverse homeomorphisms, and pπ_m h=pv_0π_{n_0}=π_N.

## 4. Scalar normalization for every continuous nonconstant interval function

**Lemma.** For every nonconstant continuous r:I→ℝ and η>0 there exist a nondegenerate closed subinterval J, a continuous nondecreasing H:ℝ→I, and a homeomorphism ℓ:J→I such that H∘r and ℓ agree at the endpoints of J and are uniformly within η on J.

Proof. Choose an oriented subinterval on which the final endpoint value is larger than the initial one (reverse time if necessary). Let A be the minimum there, u its last occurrence, v the final endpoint, and B=r(v)>A. Then r(u)=A, r(t)>A on (u,v]. Pick M≥1 with 1/M<η. Set t_M=v; choose A<α_M<β_M<B. For i=M,...,2, after the levels α_i,β_i and cut t_i have been fixed, choose t_{i−1}∈(u,t_i) so that r(t)<α_i for t∈[u,t_{i−1}], possible by continuity at u. The minimum μ=min_{[t_{i−1},v]}r is strictly greater than A, since t_{i−1}>u and the interval is compact. Choose A<α_{i−1}<β_{i−1}<min(μ,α_i). Put t_0=u.

For each i define R_i(z)=max(0,min(1,(z−α_i)/(β_i−α_i))). Put H=(1/M)∑R_i. For t∈[t_{i−1},t_i], every ramp with index j<i is 1 (its β_j lies below the minimum on [t_j,v], and t≥t_j), and every ramp with j>i is 0 (t≤t_{j−1} and the initial segment to that cut lies below α_j). Thus H(r(t))∈[(i−1)/M,i/M]. The polygon ℓ interpolating (t_i,i/M) lies in the same strip, so the uniform error is ≤1/M<η. Both endpoint values are exactly 0,1. Undo any time reversal, which merely makes ℓ decreasing. The case M=1 requires no inner cuts. The argument does not require finite extrema, local monotonicity, differentiability, or bounded variation. ∎

## 5. Scalar approximation on Y using S and its dense family C

Let F:Y→ℝ be continuous and nonconstant and let η>0. Since σ_lπ_l approximates id uniformly, Fσ_lπ_l→F uniformly by compactness, so Fσ_l is nonconstant for some l. Apply the interval lemma to r=Fσ_l with error <η/4, obtaining J,H,ℓ. Fix H at this point, before increasing the coordinate index. Choose m≥l large enough that ||HF−HFσ_mπ_m||∞<η/4 (uniform continuity of HF).

Let c_m=HFσ_m:I→I. The map j=π_mσ_l|_J is an embedding onto a nondegenerate closed interval J_m (it is a composite of the sections, or the identity). Since σ_mπ_mσ_l=σ_l, c_m∘j=HFσ_l|_J. Replace c_m on J_m by ℓ∘j^{-1}. The replacement is continuous at both endpoints because of the exact endpoint identities in the interval lemma; it differs by <η/4 there and is unchanged off J_m. The resulting c:I→I has a full branch, thus c∈S. Since C is uniformly dense in S, choose p∈C with ||p−c||∞<η/4. The three errors give ||HF−pπ_m||∞<η. This is the entire scalar approximation step. In particular it avoids the earlier uncontrolled error/regular-band-width ratio and avoids rational polygon approximation.

## 6. Conclusion, including all target continua

Let q:Y→X be an arbitrary continuous surjection onto a nondegenerate metric continuum. Pick distinct points a,b∈X and set φ(z)=d_X(z,a). Then F=φq is continuous and nonconstant by surjectivity. For a given ε>0 choose N,δ as in Section 2. Apply Section 5 with η=δ/3 to obtain H,m,p, then Section 3 to obtain h with pπ_m h=π_N. Hence for all x∈Y,

|Hφq h(x)−π_N(x)|<δ/3.

For qh(x)=qh(y), the scalar terms coincide, so |π_N(x)−π_N(y)|<2δ/3<δ and d(x,y)<ε/2. Every fibre diameter is at most ε/2, strictly below ε. qh is continuous and onto. The universal quantifiers on q, X, ε are therefore discharged without any finite-support, local-connectivity, dimension, or factorization condition. Nondegeneracy of X is necessary (a singleton target cannot have arbitrarily small fibres). Y contains an arc by Section 2. This proves the proposed classical statement. ∎

## 7. Equivalent bounded extension argument used in Lean

For clarity, the machine-oriented proof uses the following alternative to patching a closed interval. Reparametrize J by the inverse of ℓ to obtain a continuous embedding e:I→I with |H(r(e(t)))−t|<η/4. Put j=π_m σ_l e. This is injective because B_l^m j=e. Then c_m j is uniformly within η/4 of the identity on I. Define D on the closed set j(I) by D(j(t))=t−c_m(j(t)); this is well-defined and continuous, and |D|≤η/4. The bounded Tietze extension theorem extends D to I with the same bound. Set c=clamp(c_m+D), where clamp projects the real line to I. Since clamping is nonexpansive relative to every point of I, ||c−c_m||∞≤η/4; moreover cj=id exactly. Thus c belongs to the split-map class. Uniform density yields p∈C with ||p−c||∞<η/4. This proof works in either orientation and requires no rational polygon representation.

## 8. Scope and verification

The formal target in Topology by Example, `LewisEpsilonPremapCharacterizesPseudoArc`, quantifies over metrizable topological targets rather than explicit metrics. Classically this is equivalent by choosing a compatible metric; formal integration must implement that bridge and the fact that the pseudo-arc admits no embedded nondegenerate interval. The local `Counterexample` definition is not a proof of the existence theorem. A full Lean certificate must prove `CichonR45.counterexample : CichonR45.Counterexample`, then the negation of the exact upstream declaration, without extra hypotheses or new axioms.

The construction is related to projective Fraïssé methods, but it does not apply the all-surjections Fraïssé theorem for the pseudo-arc: the split maps have an additional right-inverse restriction essential to the embedded arc. Prior work and priority require independent literature review. See PUBLICATION_AUDIT_R51.md for the bibliographic audit, related work, and unresolved validation obligations. The upstream adapter is a separate integration draft because the toolchains differ. No submission or claim of priority has been made.
