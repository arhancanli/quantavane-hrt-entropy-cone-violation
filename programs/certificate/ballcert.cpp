// ballcert.cpp: certified bracket for one maximin entropy (4G = 1) by complex disc arithmetic in double precision.  Section 10 of the paper; names: see ../README.txt.
// Variables t in [0,pi/2], theta: c = sin t, s = cos t, rho = s/(1+c); area element s/c^2 dt dtheta.  Residuals written with p = dX, q = dT; the test G^2 > 0 uses G^2 = (1+|p|^2)(1-|q|^2) + (p.q)^2.
// Quadrature: tensor Gauss rule with 2 to 10 nodes; the error is bounded by the maximum of the integrand on the product of two ellipse boundaries (maximum principle).
// Rounding: every operation adds a multiple of 2^-53 to the radius. Outside assumptions: IEEE double arithmetic (no -ffast-math, no contraction), and exp, sin, cos, log, atan2, sqrt, hypot of the library have a relative error of at most 4 * 2^-53.
// usage: ballcert trial.txt h eta uB uC uA uD vA vD vB vC tol [seconds [q0 q1]]    (q0 q1: test of a part only, prints PARTIAL; 'control' or 'point t theta ...' instead of tol: tests; u.. v.. = weights 0/1/e: 'e' means eta)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <chrono>
using namespace std;
static const double U = 1.2e-16, UP = 1 + 1e-15, TINY = 1e-300; static bool bad = false;
struct R { double m, r; R(double m = 0, double r = 0) : m(m), r(r) {} };
struct Z { double x, y, r; Z(double x = 0, double y = 0, double r = 0) : x(x), y(y), r(r) {} Z(const R& a) : x(a.m), y(0), r(a.r) {} };
static inline double ab(const R& a) { return fabs(a.m); } static inline double ab(const Z& a) { return sqrt(a.x * a.x + a.y * a.y) * UP; }
static inline double hi(const R& a) { return (fabs(a.m) + a.r) * UP; } static inline double hi(const Z& a) { return (ab(a) + a.r) * UP; }
static inline double lo(const R& a) { return fabs(a.m) * (1 - 1e-15) - a.r * UP; } static inline double lo(const Z& a) { return ab(a) * (1 - 3e-15) - a.r * UP; }
static inline R operator+(R a, R b) { double m = a.m + b.m; return R(m, (a.r + b.r + U * fabs(m)) * UP); } static inline R operator-(R a) { return R(-a.m, a.r); } static inline R operator-(R a, R b) { return a + (-b); }
static inline R operator*(R a, R b) { double m = a.m * b.m; return R(m, (fabs(a.m) * b.r + fabs(b.m) * a.r + a.r * b.r + U * fabs(m)) * UP + TINY); }
static inline Z operator+(Z a, Z b) { double x = a.x + b.x, y = a.y + b.y; return Z(x, y, (a.r + b.r + U * (fabs(x) + fabs(y))) * UP); } static inline Z operator-(Z a) { return Z(-a.x, -a.y, a.r); } static inline Z operator-(Z a, Z b) { return a + (-b); }
static inline double qa(const Z& a) { double x = fabs(a.x), y = fabs(a.y); return x > y ? x + 0.41422 * y : y + 0.41422 * x; }   // |a| <= max + (sqrt 2 - 1) min
static inline Z operator*(Z a, Z b) { double A = qa(a), B = qa(b); return Z(a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x, (A * b.r + B * a.r + a.r * b.r + 4 * U * A * B) * UP + TINY); }
static inline Z operator*(double k, Z a) { return Z(k * a.x, k * a.y, (fabs(k) * a.r + 2 * U * fabs(k) * (fabs(a.x) + fabs(a.y))) * UP + TINY); } static inline R operator*(double k, R a) { return R(k * a.m, (fabs(k) * a.r + U * fabs(k * a.m)) * UP + TINY); }
static inline R inv(R a) { double l = lo(a); if (!(l > 0)) { bad = true; return R(0, 1e300); } double m = 1 / a.m; return R(m, (a.r / l * fabs(m) + U * fabs(m)) * (UP + 1e-15)); }
static inline Z inv(Z a) { double l = lo(a); if (!(l > 0)) { bad = true; return Z(0, 0, 1e300); } double n = a.x * a.x + a.y * a.y, q = 1 / sqrt(n); return Z(a.x / n, -a.y / n, (a.r / l * q + 8 * U * q) * (1 + 4e-15)); }
template <class T, class S> static inline T operator/(T a, S b) { return a * inv(T(b)); }
static inline R sqrtp(R a) { double l = a.m - a.r * UP; if (!(l > 0)) { bad = true; return R(0, 1e300); } double m = sqrt(a.m); return R(m, (a.r / m + 4 * U * m) * (1 + 4e-15)); }
static inline Z sqrtp(Z a) { if (!(a.x - a.r * UP > 0)) { bad = true; return Z(0, 0, 1e300); } double n = hypot(a.x, a.y), u = sqrt((n + a.x) / 2), v = a.y / (2 * u), q = sqrt(n); return Z(u, v, (a.r / q + 16 * U * q) * (1 + 4e-15)); }  // right half-plane: |sqrt a - sqrt b| <= |a-b|/sqrt|b|
static inline Z expz(Z a) { double e = exp(a.x); return Z(e * cos(a.y), e * sin(a.y), (e * (exp(a.r) * (1 + 1e-15) - 1) + 16 * U * e) * (1 + 4e-15)); }
static inline Z logz(Z a) { double l = lo(a); if (!(a.x - a.r * UP > 0)) { bad = true; return Z(0, 0, 1e300); } double x = log(hypot(a.x, a.y)), y = atan2(a.y, a.x); return Z(x, y, (a.r / l + 8 * U * (2 + fabs(x) + fabs(y))) * (1 + 4e-15)); }   // |log a - log b| <= |a-b|/min|.| in the right half-plane
static inline Z conjz(Z a) { return Z(a.x, -a.y, a.r); }
static const double PI = 3.141592653589793; static const R Pi(PI, 1.3e-16);
// ---------- the bump f = ((cos th - 4/5)/(1/5))^4, |th| < w: W(x) = g0 + 2 sum g_m x^m; closed form -g0 + (1/(i pi)) (p L + R0)
static Z e1(0.8, 0.6, 2e-16), e0(0.8, -0.6, 2e-16); static double pc[9]; static Z rc[8]; static R g0, w0, gm[101];
static void init() {
    double c[9] = {1}; int n = 1;                                            // (t/2 + 1/(2t) - 4/5)/(1/5) = (5 t + 5/t - 8)/2
    for (int k = 0; k < 4; k++) { double d[9] = {0}; for (int i = 0; i < n; i++) { d[i] += 5 * c[i]; d[i + 1] -= 8 * c[i]; d[i + 2] += 5 * c[i]; } n += 2; memcpy(c, d, sizeof d); }
    for (int i = 0; i < 9; i++) pc[i] = c[i] / 16;                            // integers/16, exact
    w0 = R(atan2(0.6, 0.8), 4e-16); Z pw[10], qw[10]; pw[0] = qw[0] = Z(1); for (int i = 1; i < 10; i++) { pw[i] = pw[i - 1] * e1; qw[i] = qw[i - 1] * e0; }
    auto I = [&](int k) { if (k == 0) return Z(0, 2, 0) * Z(w0); Z a = k > 0 ? pw[k] - qw[k] : qw[-k] - pw[-k]; return a / Z(double(k)); };
    for (int j = 1; j <= 4; j++) { for (int i = 0; i < j; i++) rc[j - 1 - i + 4] = rc[j - 1 - i + 4] + pc[j + 4] * I(i + 1); for (int i = 1; i <= j; i++) rc[4 - (j + 1 - i)] = rc[4 - (j + 1 - i)] - pc[4 - j] * I(1 - i); }
    for (int m = 0; m <= 100; m++) { R s; for (int j = -4; j <= 4; j++) { int k = j - m; double v = sin(k * w0.m); s = s + pc[j + 4] * (k ? R(2 * v, 2 * (abs(k) * w0.r + 4 * U)) / R(k) : 2.0 * w0); } gm[m] = s / (2.0 * Pi); }
    g0 = gm[0];
}
struct W3 { Z a, b, c; };                                                      // W, W', W' + x W''
struct Br { bool ser = false; int n = 0; Z x0, a[56]; double tl[2][3]; };     // Taylor polynomial of W at x0 with tails for |x - x0| <= r1 (ellipses) and <= r2 (real nodes)
static int NT_MAX = 54;
static bool taylor(Z ball, double r2, Br& o) {                                // closed form expanded at the centre of the ball; radius of the ball = r1
    Z x0(ball.x, ball.y, 0); double r1 = ball.r * UP; o.x0 = x0; if (hi(ball) < 0.55) { o.ser = true; return true; } o.ser = false;
    Z d1 = e1 - x0, d0 = e0 - x0; double de = min(lo(d1), lo(d0)), D = min(0.95 * de, 0.6 * lo(x0)); if (!(D > 0) || r1 > 0.6 * D) return false;
    double q = r1 / D, qn = r2 / D; int n = 8; while (n < NT_MAX && (1e6 * n * n * pow(q, n) > 1e-4 * r1 * r1 || 1e6 * n * n * pow(qn, n) > 1e-13 * r2 * r2)) n++; o.n = n;
    static Z p[56], p2[56], L[56], xi4[56], rr[8], s[56]; Z xi = inv(x0), f = xi; double sg = 1;
    for (int k = 0; k <= n; k++) { p[k] = (2.5 * sg) * f; double b = (k + 1.) * (k + 2.) * (k + 3.) / 6 * sg; xi4[k] = b * (f * (xi * xi * xi)); f = f * xi; sg = -sg; } p[0] = p[0] + 2.5 * x0 - Z(4); p[1] = p[1] + Z(2.5);
    for (int h2 = 0; h2 < 2; h2++) { for (int k = 0; k <= n; k++) { Z v; for (int i = 0; 2 * i < k; i++) v = v + p[i] * p[k - i]; v = 2.0 * v; if (k % 2 == 0) v = v + p[k / 2] * p[k / 2]; p2[k] = v; } for (int k = 0; k <= n; k++) p[k] = p2[k]; }
    Z v = d1 * inv(d0); double ps = atan2(v.y, v.x); if (ps < -0.85) ps += 2 * PI; L[0] = logz(v * Z(cos(ps), -sin(ps), 4e-16)) + Z(0, ps, 0); Z i1 = inv(d1), i0 = inv(d0), f1 = i1, f0 = i0; for (int k = 1; k <= n; k++) { L[k] = (1. / k) * (f0 - f1); L[k].r += 4 * U * ab(L[k]); f1 = f1 * i1; f0 = f0 * i0; }
    for (int k = 0; k < 8; k++) rr[k] = rc[k]; for (int a = 0; a < 8; a++) for (int k = 6; k >= a; k--) rr[k] = rr[k] + x0 * rr[k + 1];   // Taylor shift
    Z u = Z(0, -1, 0) * Z(inv(Pi)); for (int k = 0; k <= n; k++) { Z w; for (int i = 0; i <= k; i++) w = w + p[i] * L[k - i]; for (int i = 0; i < 8 && i <= k; i++) w = w + rr[i] * xi4[k - i]; o.a[k] = u * w; } o.a[0] = o.a[0] - Z(g0); if (bad) return false;
    double xm = lo(x0) - D, xp = hi(x0) + D, Rm = 0; for (int l = -4; l < 4; l++) Rm += hi(rc[l + 4]) * (l < 0 ? pow(xm, l) : pow(xp, l)); double lr = log((hi(d1) + D) / (lo(d0) - D)), ls = log((hi(d0) + D) / (lo(d1) - D));
    double Mw = 1 + (pow(2.5 * (xp + 1 / xm) + 4, 4) * (max(lr, ls) + 12) + Rm) / 3.14;       // |W| on |x - x0| <= D: |Im L| < 12 there because the disc has no zero of e1 - x, e0 - x and each argument changes by less than pi/2
    for (int j = 0; j < 2; j++) { double rj = j ? r2 : r1, qq = rj / D, N = n + 1, tt = 2 * Mw * pow(qq, N) / pow(1 - qq, 3) * (1 + 1e-9); o.tl[j][0] = tt; o.tl[j][1] = tt * N / rj; o.tl[j][2] = tt * N * N / rj / rj; }
    return !bad;
}
static W3 bump(Z x, const Br& B, int real) {
    W3 o; if (B.ser) {                                                        // |x| <= 0.55: tail sum_{m>80} 2 g0 m^2 |x|^m <= 1e-15
        for (int m = 80; m >= 0; m--) { o.a = o.a * x + Z((m ? 2. : 1.) * gm[m]); if (m) { o.b = o.b * x + Z((2. * m) * gm[m]); o.c = o.c * x + Z((2. * m * m) * gm[m]); } }
        o.a.r += 1e-15; o.b.r += 1e-15; o.c.r += 1e-15; return o; }
    Z y = x - B.x0, w, w1, w2; for (int k = B.n; k >= 0; k--) { w2 = w2 * y + w1; w1 = w1 * y + w; w = w * y + B.a[k]; }                   // w, w', w''/2
    const double* tl = B.tl[real]; w.r += tl[0]; w1.r += tl[1]; w2.r += tl[2]; o.a = w; o.b = w1; o.c = w1 + 2.0 * (x * w2); return o;
}
// ---------- trial fields
static int M, K; static vector<Z> co[4];                                      // u, v, q, p : M+1 rows of K
static double h, eta; static R wu[4], wv[4];                                  // weights of B, C, A, D in U and in V, with sign and size
static const double CEN[4] = {45, 225, 135, 315};
static Z ROT[4];                                                               // e^{-i theta_P}, radius 3e-16: rotations() proves that the exact numbers (+-1 +-i)/sqrt 2 lie in these discs, or stops
static void rotations() {
    const double SQ = 0.70710678118654752, E = 4.8336e-17; const int sx[4] = {1, -1, -1, 1}, sy[4] = {-1, 1, -1, 1};     // the double SQ is larger than 1/sqrt 2 by E, up to 1e-21
    for (int b = 0; b < 4; b++) { double a = CEN[b] * PI / 180; ROT[b] = Z(cos(a), -sin(a), 3e-16); double dx = sx[b] * ROT[b].x - SQ, dy = sy[b] * ROT[b].y - SQ;     // both differences are exact
        if (!(hypot(dx + E, dy + E) < 2.9e-16)) { printf("FAILED rotation constants\n"); exit(1); } }
}
template <class T> struct V2 { T a, b; }; template <class T> static inline V2<T> operator+(V2<T> x, V2<T> y) { return {x.a + y.a, x.b + y.b}; } template <class T> static inline V2<T> operator-(V2<T> x, V2<T> y) { return {x.a - y.a, x.b - y.b}; } template <class T> static inline T dot(V2<T> x, V2<T> y) { return x.a * y.a + x.b * y.b; } template <class T> static inline V2<T> operator*(T k, V2<T> y) { return {k * y.a, k * y.b}; }
template <class T> struct Pt { T c, s, ct, st, dn; Z x, xt, y, yt; };        // y = x/s, yt = x~/s: every angular derivative is divided by s exactly
static inline void re2(Z f, Z, R& o) { o = R(f.x, f.r); } static inline void re2(Z f, Z g, Z& o) { o = 0.5 * (f + g); }
static inline void im2(Z f, Z, R& o) { o = R(f.y, f.r); } static inline void im2(Z f, Z g, Z& o) { Z d = 0.5 * (f - g); o = Z(d.y, -d.x, d.r); }
template <class T> static const bool isR = false; template <> const bool isR<R> = true;
struct Cf { Z A[4][32], B[4][32], A1[4][32], B1[4][32]; };                     // coefficients of x^m and of x~^m at one value of c, and their c-derivatives
static void coef(Z c, Cf& F, bool real) {
    Z ck[8]; ck[0] = Z(1); for (int k = 1; k < K; k++) ck[k] = ck[k - 1] * c;
    for (int w = 0; w < 4; w++) for (int m = 0; m <= M; m++) { Z A, B, A1, B1; const Z* q = &co[w][m * K]; for (int k = 0; k < K; k++) { A = A + q[k] * ck[k]; if (k + 1 < K) A1 = A1 + (k + 1.) * (q[k + 1] * ck[k]); if (!real) { B = B + conjz(q[k]) * ck[k]; if (k + 1 < K) B1 = B1 + (k + 1.) * (conjz(q[k + 1]) * ck[k]); } } F.A[w][m] = A; F.A1[w][m] = A1; F.B[w][m] = B; F.B1[w][m] = B1; }
}
template <class T> static void series(int w, const Pt<T>& P, const Cf& F, T& H, T& D, T& Th) {   // H, (rho dH/drho)/s, (dH/dtheta)/s of the expansion number w
    Z a[3], b[3]; for (int m = M; m >= 0; m--) { a[0] = a[0] * P.x + F.A[w][m]; if (m) a[1] = a[1] * P.x + double(m) * F.A[w][m]; a[2] = a[2] * P.x + F.A1[w][m]; if (!isR<T>) { b[0] = b[0] * P.xt + F.B[w][m]; if (m) b[1] = b[1] * P.xt + double(m) * F.B[w][m]; b[2] = b[2] * P.xt + F.B1[w][m]; } }
    T d0, d1, i; a[1] = a[1] * P.y; if (!isR<T>) b[1] = b[1] * P.yt; re2(a[0], b[0], H); re2(a[1], b[1], d0); re2(a[2], b[2], d1); D = d0 - P.s * d1; im2(a[1], b[1], i); Th = -i;
}
template <class T> static V2<T> trialgrad(const Pt<T>& P, T H, T D, T Th) { return {P.c * D - 3.0 * (P.s * H) - P.c * P.c * H * P.ct * P.dn, P.c * (Th + H * P.st * P.dn)}; }          // divided by c^2
#ifdef OLD_DUAL                                                             // a wrong formula (one factor c too many in the last term), kept only to show that the controls reject it
template <class T> static V2<T> dualrot(const Pt<T>& P, T H, T D, T Th) { return {Th - H * P.st * P.dn, -(D + H * P.c * P.c * P.ct * P.dn)}; }
#else
template <class T> static V2<T> dualrot(const Pt<T>& P, T H, T D, T Th) { return {Th - H * P.st * P.dn, -(D + H * P.c * P.ct * P.dn)}; }
#endif                                                                       // divided by c^2
template <class T> static void dens(const Pt<T>& P, const Br (*br)[2], const Cf& cf, T* o, T* aux, V2<T>* fo = nullptr) {
    V2<T> Pa{T(0), T(0)}, Qa{T(0), T(0)};
    for (int b = 0; b < 4; b++) { bool nu = wu[b].m != 0, nv = wv[b].m != 0; if (!nu && !nv) continue; Z ro = ROT[b], rt = conjz(ro); W3 f = bump(P.x * ro, br[b][0], isR<T>), g; if (!isR<T>) g = bump(P.xt * rt, br[b][1], 0);
        Z y = P.y * ro, yt = P.yt * rt; f.b = f.b * y; f.c = f.c * y; if (!isR<T>) { g.b = g.b * yt; g.c = g.c * yt; } T F, F1, F2, G1, G2; re2(f.a, g.a, F); re2(f.b, g.b, F1); re2(f.c, g.c, F2); im2(f.b, g.b, G1); im2(f.c, g.c, G2);
        T e = F + P.c * P.s * F1; V2<T> v{P.c * (P.c * F1 + F2 - e * P.ct * P.dn), e * P.st * P.dn - (G1 + P.c * G2)};     // F1 = Phi_1/s etc.
        if (nu) Pa = Pa + T(wu[b]) * v; if (nv) Qa = Qa + T(wv[b]) * v; }
    T c2 = P.c * P.c, H[4], D[4], Th[4]; for (int w = 0; w < 4; w++) series(w, P, cf, H[w], D[w], Th[w]);
    V2<T> f = trialgrad(P, H[0], D[0], Th[0]), g = trialgrad(P, H[1], D[1], Th[1]), sq = dualrot(P, H[2], D[2], Th[2]), sp = dualrot(P, H[3], D[3], Th[3]);
    if (fo) { fo[0] = Pa; fo[1] = Qa; fo[2] = c2 * f; fo[3] = c2 * g; fo[4] = c2 * sq; fo[5] = c2 * sp; }
    V2<T> pu = Pa + c2 * f, pv = Qa + c2 * g; T hf(0.5); V2<T> p = hf * (pv - pu), q = hf * (pu + pv); T p2 = dot(p, p), q2 = dot(q, q), pq = dot(p, q);
    T PP = dot(pu, pv), J = pu.a * pv.b - pu.b * pv.a, J4 = 0.25 * (J * J), one(1), E = PP + J4;              // G^2 = 1 - PP - J^2/4 is the same number as (1+p2)(1-q2)+pq^2; the difference form is used only for G-1
    T G2 = (one + p2) * (one - q2) + pq * pq, G = sqrtp(one - E), Gi = inv(G), g1 = inv(one + G);             // G - 1 = -E/(1+G);  G - 1 + PP/2 = -J^2/(4(1+G)) - PP E/(2 (1+G)^2)
    T I = -(J4 * g1) - 0.5 * (PP * E * g1 * g1) - 0.5 * (c2 * c2 * dot(f, g));
    // Gq + q = (1-1/G) q - (p2 q - pq p)/G, Gp - p = (1/G - 1) p + (pq q - q2 p)/G, and p2 q - pq p = (p x q)(-p_b, p_a), q2 p - pq q = -(p x q)(-q_b, q_a), p x q = -J/2 ;  dual fields: Gq = -dT_a + rot, Gp = dX_a + rot
    T k = -(E * g1 * Gi); V2<T> tX = hf * (g - f), tT = hf * (f + g); T j2 = 0.5 * (Gi * J); V2<T> rq = k * q + j2 * V2<T>{-p.b, p.a} - c2 * (tT + sq), rp = (-k) * p - j2 * V2<T>{-q.b, q.a} + c2 * (tX - sp);
    T ci = inv(P.c), w = P.s * (ci * ci), A2 = inv(one - q2), rp2 = dot(rp, rp); o[0] = w * I; o[1] = w * (0.5 * (one + 0.5 * p2)) * dot(rq, rq); o[2] = w * (G * G * G) * A2 * A2 * rp2; aux[0] = q2; aux[1] = one - G2; aux[2] = rp2;
}
static double GX[5][5], GW[5][5];                                          // rules with 2, 4, 6, 8, 10 nodes;                           // Gauss nodes and weights (from export.py; correct to 1e-16)
static Z sinz(Z a) { Z i(0, 1, 0), e = expz(i * a), f = expz(-(i * a)); Z d = 0.5 * (e - f); return Z(d.y, -d.x, d.r); } static Z cosz(Z a) { Z i(0, 1, 0); return 0.5 * (expz(i * a) + expz(-(i * a))); }
static Pt<Z> mk(Z t, Z th) { Pt<Z> P; P.c = sinz(t); P.s = cosz(t); Z i(0, 1, 0), e = expz(i * th), f = expz(-(i * th)); P.ct = 0.5 * (e + f); Z d = 0.5 * (e - f); P.st = Z(d.y, -d.x, d.r); Z g = inv(Z(1) + P.c); P.y = g * e; P.yt = g * f; P.x = P.s * P.y; P.xt = P.s * P.yt; P.dn = 2.0 * (g * (inv(Z(1) + P.x) * inv(Z(1) + P.xt))); return P; }   // 1 + s cos th = (1+c)/2 (1+x)(1+x~)
static Pt<R> mkr(R t, R th) { Pt<R> P; auto S = [](R a) { double v = sin(a.m); return R(v, (a.r + 4 * U) * UP); }; auto C = [](R a) { double v = cos(a.m); return R(v, (a.r + 4 * U) * UP); }; P.c = S(t); P.c.r = (t.r + 4 * U * fabs(P.c.m)) * UP; P.s = C(t); P.ct = C(th); P.st = S(th); P.dn = inv(R(1) + P.s * P.ct); P.y = Z(inv(R(1) + P.c)) * Z(P.ct.m, P.st.m, P.ct.r + P.st.r); P.x = Z(P.s) * P.y; return P; }
struct Tot { double v[3] = {0, 0, 0}, e[3] = {0, 0, 0}, ge[3] = {0, 0, 0}, cr[3] = {0, 0, 0}, T2 = 0, D1 = 0, ts = 0; long cells = 0, crude = 0, evals = 0, tried = 0; double sT = 0; } S;
static double tol, ghi[4]; static const double CR = 0.02; static long why[5];
static void prep() {                                                          // g_b = (1+4/pi^2)^(1/2) sup |p'|, p'(y) = f'(s) + f(s) tan(th/2) = y^3 (y tan((cen+s)/2) - 20 sin s), y = 5 cos s - 4: range on 500 pieces, using monotonicity on each half
    for (int b = 0; b < 4; b++) { double c0 = (CEN[b] > 180 ? 360 - CEN[b] : CEN[b]) * PI / 180, g = 0, e = 1e-9; int N = 500; for (int i = -N; i < N; i++) { double s0 = w0.m * i / N, s1 = w0.m * (i + 1) / N, in = min(fabs(s0), fabs(s1)), out = max(fabs(s0), fabs(s1)), yh = 5 * cos(in) - 4 + e, yl = max(0.0, 5 * cos(out) - 4 - e);
            double up_ = yh * tan((c0 + s1) / 2) - 20 * sin(s0) + e, dn = yl * tan((c0 + s0) / 2) - 20 * sin(s1) - e; g = max(g, yh * yh * yh * max(fabs(up_), fabs(dn))); } ghi[b] = g * 1.1855 * (1 + 1e-9); } }   // (1+4/pi^2)^(1/2) = 1.18545...
static double dist(double a, double b) { double d = fabs(remainder(a - b, 2 * PI)); return d; }
static double farc(int b, double tc, double tr, double thc, double thr) {      // sup over the cell of 3 (1/2pi) int f/(1-s cos)^2, so |P_b| <= c^2 farc; < 0 if the cell is within 0.1 of the support: then the global bound ghi is used (the supports are 0.283 apart, so never for two bumps)
    double al = CEN[b] * PI / 180, d = dist(thc, al) - thr; if (d <= w0.m + 0.1) return -1; double s = 0; int n = 200; double dt = 2 * w0.m / n; for (int i = 0; i < n; i++) { double a = -w0.m + i * dt, a1 = a + dt, y = 5 * cos(min(fabs(a), fabs(a1))) - 4 + 1e-15, c = cos(max(0.0, d - a1)); double den = 1 - max(c, 0.0); s += y * y * y * y / (den * den) * dt; } (void)tc; (void)tr; return 3 * s / (2 * PI) * (1 + 1e-9);
}
static const double TS = 0.3;                                                 // every cell must satisfy sup|rho_p| <= TS inf c1, c1 = (1-|q|^2)^(3/2)/(2 G^2), with the suprema of that cell
static double tstar(double T2, double D1, double rp2) { return T2 < 1 ? sqrt(rp2) * 2 * (1 + D1) / pow(1 - T2, 1.5) * (1 + 1e-12) : 1e300; }
static bool crude(double tc, double tr, double thc, double thr) {              // bounds without analyticity on a small real cell
    double cm = min(1.0, tc + tr), nu = 0, nv = 0, fu = 0, fv = 0; 
    for (int b = 0; b < 4; b++) for (int k = 0; k < 2; k++) { double w = hi(k ? wv[b] : wu[b]); if (w == 0) continue; double q = farc(b, tc, tr, thc, thr); if (q < 0) (k ? nv : nu) += w * ghi[b]; else (k ? fv : fu) += w * q; }
    if (nu > 0 && nv > 0) return false;
    Pt<Z> P; P.c = Z(sin(tc), 0, tr + 1e-15); P.s = Z(cos(tc), 0, tr + 1e-15); Z g = inv(Z(1) + P.c); Z e = expz(Z(0, 1, 0) * Z(thc, 0, thr + 1e-15)); P.y = g * e; P.yt = g * conjz(e); P.x = P.s * P.y; P.xt = P.s * P.yt; if (bad) return false;
    double dl; { Z d = Z(1) + P.s * (0.5 * (e + conjz(e))); dl = d.x - d.r * UP; } double Hh[4], Dh[4], Th[4]; static Cf cf; coef(P.c, cf, false); for (int w = 0; w < 4; w++) { Z H, D, T; series(w, P, cf, H, D, T); Hh[w] = hi(H); Dh[w] = hi(P.c * D); Th[w] = hi(P.c * T); }
    auto tg = [&](int w) { return Dh[w] + Th[w] + 3 * Hh[w]; };                 // |grad(c^2 H) + c^2 H n| <= c^2 (|cD/s| + |c dH/s| + 2|H| + |H|)
    double fph = tg(0), fch = tg(1), far_ = nu > 0 ? fv + fch : fu + fph, oth = nu > 0 ? nu + cm * cm * (fu + fph) : nv + cm * cm * (fv + fch); double m1 = far_ * oth, m0 = m1 * cm * cm, sq = sqrt(oth * oth + cm * cm * far_ * cm * cm * far_); if (m0 > 0.4 || (oth + cm * cm * far_) / 2 > 0.98) return false;
    double T2c = pow((oth + cm * cm * far_) / 2, 2), D1c = m0 + m0 * m0 / 4;
    // int over the cell of s/c^2 c^(2j) <= 2 thr int c^(2j-2) dc <= 2 thr 2 tr cm^(2j-2)
    double ar = 4 * tr * thr * (1 + 1e-9); double g4 = m1 * m1 / 6 + fph * fch / 2; S.cr[0] += ar * cm * cm * g4;   // |G-1+P/2| <= m0^2/6 for m0 <= 0.4
    double base = m1 / 2 * (1 + 3 * m0) * sq + (fph + fch) / 2;
    for (int w = 2; w < 4; w++) { double sig = Dh[w] + Th[w] + Hh[w] * min(2.0, dl > 0 ? cm / dl * (1 + 1e-12) : 2.0);   // |z rot(den H)| <= c (|grad H| + |H| |grad ln den|), |grad ln den| <= min(2, c/den)
        double r = cm * base + sig; S.cr[w - 1] += ar * r * r * (w == 2 ? 0.5 * (1 + pow(oth + cm * cm * far_, 2)) : 1.75 / pow(1 - pow((oth + cm * cm * far_) / 2, 2), 2)); if (w == 3) { double q = tstar(T2c, D1c, r * r * cm * cm); if (!(q <= TS)) return false; S.ts = max(S.ts, q); } }
    S.T2 = max(S.T2, T2c); S.D1 = max(S.D1, D1c); S.crude++; return true;
}
static chrono::steady_clock::time_point T0; static double limit = 1e9; static bool stopped = false;
static void cell(double r0, double r1, double q0, double q1) {                 // t = pi/2 r, theta = 2 pi q, dyadic endpoints
    if (chrono::duration<double>(chrono::steady_clock::now() - T0).count() > limit) { stopped = true; return; }
    double rc_ = (r0 + r1) / 2, rh = (r1 - r0) / 2, qc = (q0 + q1) / 2, qh = (q1 - q0) / 2; R tc = rc_ * (0.5 * Pi), th_ = rh * (0.5 * Pi), hc = qc * (2.0 * Pi), hh = qh * (2.0 * Pi); bad = false;
    double dt = 2 * th_.m, dh = 2 * hh.m; bool ok = false; S.tried++;
    const double re = 2.5; const int NT = 14, NH = 7; static Br br[4][2]; double big = (re + 1 / re) / 2;
    if (max(dt, dh) < 0.9) { ok = true; Z t(tc.m, 0, big * th_.m * (1 + 1e-12) + 1e-15), th(hc.m, 0, big * hh.m * (1 + 1e-12) + 1e-15);    // the whole polydisc: branches, no zero of 1 + s cos th; zero of s is removable
        bad = false; Z c = sinz(t), s = cosz(t), i(0, 1, 0), e = expz(i * th), f = expz(-(i * th)), ro = s * inv(Z(1) + c); Z x = ro * e, xt = ro * f; inv(Z(1) + x); inv(Z(1) + xt); if (bad) ok = false; double rn = ab(Z(x.x, x.y) - (cosz(Z(tc)) * inv(Z(1) + sinz(Z(tc)))) * expz(i * Z(hc))) + 1e-14 + sqrt(th_.m * th_.m + hh.m * hh.m) * 1.0000001 * exp(th_.m);   // real points: |x - x0| <= |(dt, dtheta)| sup rho-factor
        for (int b = 0; b < 4 && ok; b++) { if (wu[b].m == 0 && wv[b].m == 0) continue; Z rr = ROT[b];
            for (int k = 0; k < 2 && ok; k++) { Z y = k ? xt * conjz(rr) : x * rr; ok = taylor(y, rn, br[b][k]) && !bad; } } }
    if (!ok) { why[0]++; if (getenv("DBG")) printf("poly t %.4f+-%.4f th %.2f+-%.2f\n", tc.m, th_.m, hc.m * 180 / PI, hh.m * 180 / PI); }
    int W0 = why[1], W1 = why[2]; if (ok) { double Mx[3] = {0, 0, 0}, ax[3] = {0, 0, 0}; Z cp[NT], cq[NH];
        for (int i = 0; i < NT; i++) { Z e = expz(Z(0, 2 * PI * (i + .5) / NT, PI / NT + 1e-14)); cp[i] = Z(tc) + Z(th_) * (0.5 * (re * e + inv(re * e))); } for (int j = 0; j < NH; j++) { Z e = expz(Z(0, PI * (j + .5) / NH, PI / 2 / NH + 1e-14)); cq[j] = Z(hc) + Z(hh) * (0.5 * (re * e + inv(re * e))); }  // the lower half gives conjugate values
        static Cf cf; for (int i = 0; i < NT && ok; i++) for (int j = 0; j < NH; j++) { Pt<Z> P = mk(cp[i], cq[j]); if (!j) coef(P.c, cf, false); Z o[3], a[3]; S.evals++; if (!bad) dens(P, br, cf, o, a); for (int k = 0; k < 3; k++) if (!isfinite(hi(o[k])) || !isfinite(hi(a[k]))) bad = true; if (bad) { ok = false; why[1]++; break; } for (int k = 0; k < 3; k++) { Mx[k] = max(Mx[k], hi(o[k])); ax[k] = max(ax[k], hi(a[k])); } if (ax[0] >= 0.9 || ax[1] >= 0.9 || ax[2] >= 0.002) { ok = false; why[2]++; break; } }
        double tsc = tstar(ax[0], ax[1], ax[2]); if (ok && !(tsc <= TS)) { ok = false; why[4]++; }
        double er = 0; int a = 0, NG = 0; if (ok) for (a = 0; a < 5; a++) { NG = 2 * a + 2; er = 4 * 8 * pow(re, -(2 * NG - 1)) / (re - 1) * (dt / 2) * (dh / 2) * (1 + 1e-9); bool good = true; for (int k = 0; k < 3; k++) if (Mx[k] * er > tol * (k ? 1 : 0.5) * (dt * dh / 10 + 3e-4)) good = false; if (good) break; } if (ok && a == 5) { ok = false; why[3]++; }
        if (ok) { R sum[3]; 
            for (int i = 0; i < NG; i++) for (int j = 0; j < NG; j++) { auto nd = [&](int k) { return R(k <= a ? -GX[a][k] : GX[a][NG - 1 - k], 1.2e-16); }; auto wt = [&](int k) { return R(GW[a][k <= a ? k : NG - 1 - k], 1.2e-16); }; Pt<R> P = mkr(tc + th_ * nd(i), hc + hh * nd(j)); if (!j) coef(Z(P.c), cf, true); R o[3], a[3]; S.evals++; dens(P, br, cf, o, a); R w = wt(i) * wt(j); for (int k = 0; k < 3; k++) sum[k] = sum[k] + w * o[k]; }
            if (bad) ok = false; else { R jac = th_ * hh; for (int k = 0; k < 3; k++) { R v = jac * sum[k]; S.v[k] += v.m; S.e[k] = (S.e[k] + v.r + U * fabs(S.v[k])) * UP; S.ge[k] += Mx[k] * er * UP; } S.T2 = max(S.T2, ax[0]); S.D1 = max(S.D1, ax[1]); S.ts = max(S.ts, tsc); S.cells++; if (getenv("DBG")) printf("cell %.4f %.4f th %.1f %.2f\n", tc.m, th_.m, hc.m * 180 / PI, hh.m * 180 / PI); return; } } }
    if (getenv("DBG") && ok == false && (why[1] > W0 || why[2] > W1)) printf("%s t %.4f+-%.4f th %.2f+-%.2f\n", why[1] > W0 ? "div" : "size", tc.m, th_.m, hc.m * 180 / PI, hh.m * 180 / PI);
    bad = false; if (max(dt, dh) < CR) { Tot keep = S; if (crude(tc.m, th_.m + 1e-15, hc.m, hh.m + 1e-15) && S.cr[0] - keep.cr[0] < 2e-11 && S.cr[1] - keep.cr[1] < 5e-11 && S.cr[2] - keep.cr[2] < 5e-11) return; long k = keep.tried; S = keep; S.tried = k; bad = false; }
    if (max(dt, dh) < 1e-4) { printf("FAILED at r %.6f q %.6f\n", rc_, qc); exit(1); }
    double rm = rc_, qm = qc; if (dt > 1.6 * dh) { cell(r0, rm, q0, q1); cell(rm, r1, q0, q1); } else if (dh > 1.6 * dt) { cell(r0, r1, q0, qm); cell(r0, r1, qm, q1); } else { cell(r0, rm, q0, qm); cell(r0, rm, qm, q1); cell(rm, r1, q0, qm); cell(rm, r1, qm, q1); }
}
// ---------- controls: the six vector fields at single points, tested against what they are supposed to be
static void at(double t, double th, V2<R>* fo, R* o) {
    static Br br[4][2]; static Cf cf; R a[3]; Pt<R> P = mkr(R(t), R(th)); for (int b = 0; b < 4; b++) { if (wu[b].m == 0 && wv[b].m == 0) continue; Z y = P.x * ROT[b]; taylor(Z(y.x, y.y, 1e-9), 1e-9, br[b][0]); }
    coef(Z(P.c), cf, true); dens(P, br, cf, o, a, fo); }
typedef double Six[6][2];
static void euc(double z, double y, Six r) {                                  // Euclidean components (z, y) of the six fields at the point (z, y) of the half-plane: zeta = i(1-xi)/(1+xi), frame vector e1 = direction of growing |xi|
    double dn = y * y + (1 + z) * (1 + z), a = (-y * y + (1 - z) * (1 + z)) / dn, b = (-y * (1 - z) - y * (1 + z)) / dn; b = -b;   // xi = (i - zeta)/(i + zeta)
    double r2 = a * a + b * b, th = atan2(b, a), t = atan2(1 - r2, 2 * sqrt(r2)); V2<R> f[6]; R o[3]; at(t, th, f, o);
    double p = 1 + a, q = b, m = p * p + q * q, u = (p * p - q * q) / (m * m), w = -2 * p * q / (m * m), ex = cos(th), ey = sin(th), X = ex * u - ey * w, Y = ex * w + ey * u, Ey = 2 * Y, Ez = -2 * X, n = hypot(Ey, Ez); Ey /= n; Ez /= n;   // -2i e^{i th}/(1+xi)^2 = Ey + i Ez
    for (int k = 0; k < 6; k++) { r[k][0] = f[k].a.m * Ez + f[k].b.m * Ey; r[k][1] = f[k].a.m * Ey - f[k].b.m * Ez; } }
static int control(int pts) {                                                 // dU_a, dV_a, dphi_u, dphi_v are gradients; w dU_a, w dV_a, w z^2 rot psi_q, w z^2 rot psi_p are free of divergence.  Sixth order differences at random points.
    double worst[2][6] = {{0}}, cf[3] = {45. / 60, -9. / 60, 1. / 60}; unsigned long s = 20261224; auto rnd = [&]() { s = (s * 6364136223846793005UL + 1442695040888963407UL); return (s >> 11) / 9007199254740992.0; };
    for (int i = 0; i < pts; i++) { double t = 0.12 + 1.35 * rnd(), th = 2 * PI * rnd(), ro = cos(t) / (1 + sin(t)), a = ro * cos(th), b = ro * sin(th), m = (1 + a) * (1 + a) + b * b, z = (1 - ro * ro) / m, y = 2 * b / m, d = 3e-3 * z, D[2][6][2] = {{{0}}}, W[2][6][2] = {{{0}}}; Six v0; euc(z, y, v0);
        for (int e = 0; e < 2; e++) for (int j = 1; j <= 3; j++) for (int sg = -1; sg <= 1; sg += 2) { Six v; double zz = e ? z : z + sg * j * d, yy = e ? y + sg * j * d : y; euc(zz, yy, v); for (int k = 0; k < 6; k++) for (int c = 0; c < 2; c++) { D[e][k][c] += sg * cf[j - 1] * v[k][c] / d; W[e][k][c] += sg * cf[j - 1] * v[k][c] / (zz * zz) / d; } }
        for (int k = 0; k < 6; k++) { double sc = hypot(v0[k][0], v0[k][1]) / z + 1e-12, rot = fabs(D[0][k][1] - D[1][k][0]) / sc, dv = fabs(W[0][k][0] + W[1][k][1]) * z * z / sc; worst[0][k] = max(worst[0][k], rot); worst[1][k] = max(worst[1][k], dv); } }
    const char* nm[6] = {"dU_a", "dV_a", "dphi_u", "dphi_v", "rot_q", "rot_p"}; bool need[2][6] = {{1, 1, 1, 1, 0, 0}, {1, 1, 0, 0, 1, 1}}, ok = !bad; printf("fields at %d points, relative size of curl and of div(w .):", pts);
    for (int k = 0; k < 6; k++) { printf(" %s %.1e%s %.1e%s", nm[k], worst[0][k], need[0][k] ? "(0)" : "", worst[1][k], need[1][k] ? "(0)" : ""); for (int j = 0; j < 2; j++) if (need[j][k] && !(worst[j][k] < 1e-5)) ok = false; }
    printf("\n%s\n", ok ? "CONTROL passed: every field marked (0) vanishes to 1e-5" : "CONTROL REJECTED"); return ok ? 0 : 1; }
int main(int n, char** v) {
    T0 = chrono::steady_clock::now(); if (n < 13) { printf("usage\n"); return 2; } FILE* f = fopen(v[1], "r"); int sc; if (!f || fscanf(f, "%d %d %d", &M, &K, &sc) != 3) return 2; for (int a = 0; a < 5; a++) for (int i = 0; i <= a; i++) if (fscanf(f, "%lf %lf", &GX[a][i], &GW[a][i]) != 2) return 2;
    for (int w = 0; w < 4; w++) for (int i = 0; i < (M + 1) * K; i++) { double a, b; if (fscanf(f, "%lf %lf", &a, &b) != 2) return 2; co[w].push_back(Z(ldexp(a, -sc), ldexp(b, -sc), 0)); }   // integers below 2^53, exact
    h = atof(v[2]); eta = atof(v[3]); R H(h, 2 * U * h), E = R(eta, 2 * U * eta) * H; auto wt = [&](const char* s) { return *s == '0' ? R() : *s == 'e' ? -E : -H; }; for (int i = 0; i < 4; i++) wu[i] = wt(v[4 + i]); wv[2] = wt(v[8]); wv[3] = wt(v[9]); wv[0] = wt(v[10]); wv[1] = wt(v[11]); tol = atof(v[12]); if (n > 13) limit = atof(v[13]); double qa_ = 0, qb = 1; if (n > 15) { qa_ = atof(v[14]); qb = atof(v[15]); }
    rotations(); init(); prep(); if (!strcmp(v[12], "control")) return control(200); if (!strcmp(v[12], "point")) { for (int i = 13; i + 1 < n; i += 2) { V2<R> fo[6]; R o[3]; double t = atof(v[i]); at(t, atof(v[i + 1]), fo, o); double w = cos(t) / (sin(t) * sin(t)); printf("POINT %.15e %.15e %.15e\n", o[0].m / w, o[1].m / w, o[2].m / w); } return bad; }
    const int Q[] = {0, 23, 75, 128, 181, 233, 256, 279, 331, 384, 437, 489, 512, 535, 587, 640, 693, 745, 768, 791, 843, 896, 949, 1001, 1024};   // edges close to the ends of the supports, 8.13 = 23.1/1024 turns etc.
    for (int i = 0; i < 2; i++) for (int j = 0; j < 24; j++) if (Q[j] / 1024. >= qa_ && Q[j + 1] / 1024. <= qb) cell(i * 0.125, (i + 1) * 0.125, Q[j] / 1024., Q[j + 1] / 1024.);
    for (int j = 0; j < 32; j++) if (j / 32. >= qa_ && (j + 1) / 32. <= qb) cell(0.25, 0.5, j / 32., (j + 1) / 32.); for (int i = 0; i < 2; i++) for (int j = 0; j < 8; j++) if (j / 8. >= qa_ && (j + 1) / 8. <= qb) cell(0.5 + 0.25 * i, 0.75 + 0.25 * i, j / 8., (j + 1) / 8.);
    double sq = sqrt(S.T2), ts = S.ts, kp = 2 / pow(1 + sqrt(1 - ts), 2) * (1 + 1e-12);   // E_p = kp * int; ts <= TS is the maximum over the cells of the ratio of each cell
    double e0_ = S.e[0] + S.ge[0] + S.cr[0], Eq = (S.v[1] + S.e[1] + S.ge[1] + S.cr[1]) * UP, Ep = kp * (S.v[2] + S.e[2] + S.ge[2] + S.cr[2]) * UP;
    printf("cells %ld crude %ld tried %ld evals %ld time %.2f %s\n", S.cells, S.crude, S.tried, S.evals, chrono::duration<double>(chrono::steady_clock::now() - T0).count(), stopped ? "STOPPED: incomplete" : "");
    printf("splits: polydisc %ld division %ld size %ld gauss %ld t* %ld\n", why[0], why[1], why[2], why[3], why[4]); printf("errors I: rounding %.1e gauss %.1e crude %.1e ; Eq: %.1e %.1e %.1e ; Ep: %.1e %.1e %.1e\n", S.e[0], S.ge[0], S.cr[0], S.e[1], S.ge[1], S.cr[1], S.e[2], S.ge[2], S.cr[2]);
    bool good = ts <= TS && sq < 0.99 && S.D1 < 0.99 && e0_ < 1e-6 && Eq < 1e-6 && Ep < 1e-6 && isfinite(S.v[0]), part = stopped || qb - qa_ < 1;   // false for nan
    printf("%s I %.13e +- %.2e Eq <= %.4e Ep <= %.4e sup|dT| <= %.4f sup|1-G^2| <= %.4f t* <= %.4f\n", !good ? "FAILED" : part ? "PARTIAL" : "RESULT", S.v[0], e0_, Eq, Ep, sq, S.D1, ts); return !good ? 1 : part ? 4 : 0;
}
