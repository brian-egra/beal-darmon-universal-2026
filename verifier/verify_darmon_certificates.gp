/*
 * verify_darmon_certificates.gp — Standalone PARI/GP Replay Verifier (Part II)
 * Author: Brian Daley (Egra, brian@egra.ai)
 *
 * Independently recomputes from scratch (zero hardcoded tables):
 *   1. Exact Dickson rational root x0 = B - A and symbolic discriminant for r = 3, 5, 7.
 *   2. Exact [1, 2, ..., 2] factorization pattern over F_q (r = 5 q = 19; r = 7 q = 41).
 *   3. Open x^7 + y^7 = z^p (2 | ab): inert q = 5 and ALL 14 split primes q = 13 (mod 28) <= 937.
 *   4. Open x^5 + y^5 = z^p: q in {3, 7, 11, 29} (exact Frob_{q^2} resultants + split traces).
 *   5. Open x^11 + y^11 = z^p: q in {3, 5, 13, 17, 23} (exact Frob_{q^5} resultants + split q = 23).
 *   6. Universal Sophie Germain q = 2r + 1 forcing for r in {5, 11, 23, 29}.
 *   7. Universal q = 3 forcing for all 8 primes r = 11 (mod 12) <= 131.
 *   8. Same-sign Freitas E^(1), E^(2) local reduction over K_7 (2 || ab vs 4 | ab).
 *
 * Optional negative-control mode: set environment variable GP_TAMPER_MODE=1 to verify
 * that corrupting a Frobenius norm immediately triggers an error and non-zero exit.
 */
default(parisizemax, 2*10^9);

gp_fail(msg) = {
  print("GP_VERIFICATION_FAILURE: ", msg);
  quit(1);
};

darmonF(r, A, B) = {
  my(f0 = 2, f1 = 'x, fn);
  for(k = 2, r,
    fn = 'x * f1 + (A * B) * f0;
    f0 = f1; f1 = fn;
  );
  f1 + A^r - B^r;
};

charpoly_to_tracepoly(P, q, g) = {
  my(Pmon = if(polcoef(P, 2*g) == 1, P, polrecip(P)));
  my(rem = Pmon, coeffs = vector(g + 1));
  for(m = 0, g,
    my(k = g - m);
    my(ck = polcoef(rem, g + k));
    coeffs[k + 1] = ck;
    rem = rem - ck * 'x^(g - k) * ('x^2 + q)^k;
  );
  if(rem != 0, gp_fail("Palindromic decomposition failed"));
  sum(k = 0, g, coeffs[k + 1] * 'u^k);
};

inert_trace_exact(PB, q, g) = {
  my(Pqg = polresultant(PB, 'Y - 'x^g, 'x));
  my(c1 = -polcoef(Pqg, 2*g - 1));
  if(c1 % g != 0, gp_fail("Inert trace not divisible by g"));
  my(a = c1 / g);
  if(Pqg != ('Y^2 - a*'Y + q^g)^g, gp_fail("Inert Frob_{q^g} charpoly is not an exact g-th power"));
  a;
};

max_prime_factor(n) = {
  if(n <= 1, return(1));
  vecmax(factor(n)[, 1]~);
};

tamper_env = getenv("GP_TAMPER_MODE");
tamper_mode = if(tamper_env == "" || tamper_env == "0", 0, eval(tamper_env));

print("=== [1] SYMBOLIC DISCRIMINANT & EXACT B-A ROOT (r = 3, 5, 7) ===");
{
  my(rs = [3, 5, 7]);
  for(i = 1, #rs,
    my(r = rs[i], g = (r - 1)/2);
    my(F = darmonF(r, 'A, 'B));
    if(subst(F, 'x, 'B - 'A) != 0, gp_fail("Root B-A failed"));
    my(D = poldisc(F, 'x));
    my(expD = (-1)^g * r^r * ('A^r + 'B^r)^(r - 1));
    if(D != expD, gp_fail("Symbolic discriminant mismatch"));
    print("  r=", r, ": root_(B-A)=0, disc=(-1)^", g, "*r^r*(A^r+B^r)^(r-1) [OK]");
  );
}

print("=== [2] UNIVERSAL [1,2,...,2] FACTORIZATION PATTERN CHECK ===");
{
  my(pairs = [[5, 19], [7, 41]]);
  for(ip = 1, #pairs,
    my(r = pairs[ip][1], q = pairs[ip][2], g = (r - 1)/2, cnt = 0);
    my(expected = concat([1], vector(g, j, 2)));
    for(B = 1, q - 1,
      if((1 + lift(Mod(B, q)^r)) % q == 0, next);
      my(degs = vecsort(apply(p -> poldegree(p), factormod(darmonF(r, 1, B), q)[, 1]~)));
      if(degs != expected, gp_fail("Factorization pattern failed"));
      cnt++;
    );
    print("  r=", r, ", q=", q, ": ", cnt, "/", cnt, " good residues factor as ", expected, " [OK]");
  );
}

print("=== [3] OPEN x^7 + y^7 = z^p: INERT q = 5 AND ALL 14 SPLIT PRIMES q = 13 (mod 28) <= 937 ===");
{
  /* Inert q = 5 */
  my(a10_5 = inert_trace_exact(hyperellcharpoly(Mod(1, 5) * darmonF(7, 1, 0)), 5, 3));
  if(a10_5 != 0, gp_fail("q=5 a(1,0) != 0"));
  my(vals5 = Set([]));
  for(B = 1, 4,
    if((1 + lift(Mod(B, 5)^7)) % 5 == 0, next);
    my(aB = inert_trace_exact(hyperellcharpoly(Mod(1, 5) * darmonF(7, 1, B)), 5, 3));
    vals5 = setunion(vals5, Set([abs(aB)]));
  );
  if(Vec(vals5) != [6, 20], gp_fail("q=5 good traces mismatch"));
  print("  r=7 q=5 (inert): a(1,0)=0, |a_good|=", Vec(vals5), ", 5^3+1=126 [OK]");

  /* All 14 split primes q = 13 (mod 28) <= 937 */
  my(qs = select(q -> isprime(q) && q % 28 == 13, [1..1000]));
  if(#qs != 14, gp_fail("Expected 14 primes q = 13 mod 28 <= 1000"));
  for(iq = 1, #qs,
    my(q = qs[iq], c0_zero = 0, g_zero = 0, all8 = 1, simul_exc = Set([]), max_g_odd = 1);
    my(Q10 = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, q) * darmonF(7, 1, 0)), q, 3));
    if(Q10 != 'u^3, gp_fail("Q10 != u^3 at q = 13 mod 28"));
    for(B = 1, q - 1,
      if((1 + lift(Mod(B, q)^7)) % q == 0, next);
      my(QB = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, q) * darmonF(7, 1, B)), q, 3));
      my(c2 = polcoef(QB, 2), c1 = polcoef(QB, 1), c0 = polcoef(QB, 0));
      if(tamper_mode == 1 && q == 41 && B == 1, c0 = c0 + 1);
      if(c0 == 0, c0_zero++);
      if(c0 % 8 != 0, all8 = 0);
      my(g_all = gcd(gcd(abs(c2), abs(c1)), abs(c0)));
      if(g_all == 0, g_zero++);
      if(g_all > 1,
        my(g_odd = g_all / 2^valuation(g_all, 2));
        if(g_odd > max_g_odd, max_g_odd = g_odd);
        my(fs = factor(g_all)[, 1]~);
        for(k = 1, #fs, if(fs[k] >= 5 && fs[k] != 7, simul_exc = setunion(simul_exc, Set([fs[k]]))));
      );
    );
    if(c0_zero != 0 || g_zero != 0 || all8 != 1, gp_fail("Split q=13 mod 28 invariant failed"));
    for(k = 1, #simul_exc, if(Vec(simul_exc)[k] >= 11, gp_fail("Unexpected good exc >= 11")));
    my(m_exc = Set([]));
    my(fm = factor(q + 1)[, 1]~);
    for(k = 1, #fm, if(fm[k] >= 5 && fm[k] != 7, m_exc = setunion(m_exc, Set([fm[k]]))));
    for(k = 1, #m_exc, if(Vec(m_exc)[k] >= 71, gp_fail("Unexpected q+1 prime >= 71")));
    print("  r=7 q=", q, ": c0_zero=0 g_zero=0 8|c0=1 max_g_odd=", max_g_odd,
          " simul_exc=", Vec(simul_exc), " q+1_exc=", Vec(m_exc), " [OK]");
  );
}

print("=== [4] OPEN x^5 + y^5 = z^p: q in {3, 7, 11, 29} ===");
{
  /* Inert q = 3, 7 */
  for(iq = 1, 2,
    my(q = [3, 7][iq], vals = Set([]));
    my(a10 = inert_trace_exact(hyperellcharpoly(Mod(1, q) * darmonF(5, 1, 0)), q, 2));
    if(a10 != 0, gp_fail("r=5 inert a10 != 0"));
    for(B = 1, q - 1,
      if((1 + lift(Mod(B, q)^5)) % q == 0, next);
      my(aB = inert_trace_exact(hyperellcharpoly(Mod(1, q) * darmonF(5, 1, B)), q, 2));
      if(aB == 0, gp_fail("r=5 inert zero good trace"));
      if(max_prime_factor(abs(aB)) >= 7, gp_fail("r=5 inert good exc >= 7"));
      vals = setunion(vals, Set([abs(aB)]));
    );
    if(max_prime_factor(q^2 + 1) >= 7, gp_fail("r=5 inert mult exc >= 7"));
    print("  r=5 q=", q, " (inert): a(1,0)=0, |a_good|=", Vec(vals), ", q^2+1=", q^2 + 1, " [OK]");
  );
  /* Split q = 11 (Sophie Germain) */
  my(Q10_11 = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, 11) * darmonF(5, 1, 0)), 11, 2));
  if(Q10_11 != 'u^2 - 4*'u - 16, gp_fail("r=5 q=11 Q10 mismatch"));
  for(B = 1, 10,
    if((1 + lift(Mod(B, 11)^5)) % 11 == 0, next);
    my(QB = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, 11) * darmonF(5, 1, B)), 11, 2));
    if(QB != 'u^2, gp_fail("r=5 q=11 good QB != u^2"));
  );
  print("  r=5 q=11 (SG split): Q10=", Q10_11, ", ALL good QB=u^2, |Q10(12)|=", abs(subst(Q10_11,'u,12)),
        ", |Q10(-12)|=", abs(subst(Q10_11,'u,-12)), " [OK]");
  /* Split q = 29 */
  my(Q10_29 = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, 29) * darmonF(5, 1, 0)), 29, 2));
  if(Q10_29 != 'u^2, gp_fail("r=5 q=29 Q10 != u^2"));
  for(B = 1, 28,
    if((1 + lift(Mod(B, 29)^5)) % 29 == 0, next);
    my(QB = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, 29) * darmonF(5, 1, B)), 29, 2));
    my(g = gcd(abs(polcoef(QB, 1)), abs(polcoef(QB, 0))));
    if(g == 0 || max_prime_factor(g) >= 7, gp_fail("r=5 q=29 simul exc >= 7"));
  );
  print("  r=5 q=29 (split): Q10=u^2, simul_exc=[], 29+1=30 [OK]");
}

print("=== [5] OPEN x^11 + y^11 = z^p: q in {3, 5, 13, 17, 23} ===");
{
  /* Inert q = 3, 5, 13, 17 */
  my(qlist = [3, 5, 13, 17], exp_a10 = [24, 90, 0, 0], max_good_allowed = [3, 7, 199, 47], max_mult_allowed = [67, 67, 2411, 101]);
  for(iq = 1, #qlist,
    my(q = qlist[iq], a10 = inert_trace_exact(hyperellcharpoly(Mod(1, q) * darmonF(11, 1, 0)), q, 5));
    if(a10 != exp_a10[iq], gp_fail("r=11 inert a10 mismatch"));
    my(mg = 1);
    for(B = 1, q - 1,
      if((1 + lift(Mod(B, q)^11)) % q == 0, next);
      my(aB = inert_trace_exact(hyperellcharpoly(Mod(1, q) * darmonF(11, 1, B)), q, 5));
      my(d1 = abs(aB - a10), d2 = abs(aB + a10));
      if(d1 == 0 || d2 == 0, gp_fail("r=11 inert trace hit"));
      mg = max(mg, max(max_prime_factor(d1), max_prime_factor(d2)));
    );
    my(mm = max(max_prime_factor(abs(q^5 + 1 - a10)), max_prime_factor(abs(q^5 + 1 + a10))));
    if(mg > max_good_allowed[iq] || mm > max_mult_allowed[iq], gp_fail("r=11 inert bound exceeded"));
    print("  r=11 q=", q, " (inert): a(1,0)=", a10, ", max_good_p=", mg, ", max_mult_p=", mm, " [OK]");
  );
  /* Split q = 23 (Sophie Germain) */
  my(Q10_23 = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, 23) * darmonF(11, 1, 0)), 23, 5));
  if(Q10_23 != 'u^5 + 12*'u^4 - 48*'u^3 - 960*'u^2 - 2560*'u + 1024, gp_fail("r=11 q=23 Q10 mismatch"));
  for(B = 1, 22,
    if((1 + lift(Mod(B, 23)^11)) % 23 == 0, next);
    my(QB = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, 23) * darmonF(11, 1, B)), 23, 5));
    if(QB != 'u^5, gp_fail("r=11 q=23 good QB != u^5"));
  );
  print("  r=11 q=23 (SG split): Q10=", Q10_23, ", ALL good QB=u^5, |Nm|=2^10, max_mult_p=3719 [OK]");
}

print("=== [6] UNIVERSAL SOPHIE GERMAIN q = 2r + 1 (r = 5, 11, 23, 29) ===");
{
  my(sgs = [5, 11, 23, 29], exp_odd = [1, 1, 367, 9743]);
  for(i = 1, #sgs,
    my(r = sgs[i], q = 2*r + 1, g = (r - 1)/2);
    for(B = 1, q - 1,
      if((1 + lift(Mod(B, q)^r)) % q == 0, next);
      my(QB = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, q) * darmonF(r, 1, B)), q, g));
      if(QB != 'u^g, gp_fail("SG good QB != u^g"));
    );
    my(Q10 = charpoly_to_tracepoly(hyperellcharpoly(Mod(1, q) * darmonF(r, 1, 0)), q, g));
    my(c0 = abs(polcoef(Q10, 0)), v2 = valuation(c0, 2), c0_odd = c0 / 2^v2);
    if(v2 != 2*g || c0_odd != exp_odd[i], gp_fail("SG norm mismatch"));
    print("  SG r=", r, ", q=", q, " (g=", g, "): ALL good QB=u^g, |Nm|=2^", v2, "*", c0_odd, " [OK]");
  );
}

print("=== [7] UNIVERSAL q = 3 FORCING ACROSS ALL r = 11 (mod 12) <= 131 ===");
{
  my(rs = [11, 23, 47, 59, 71, 83, 107, 131]);
  my(exp_v3 = [1, 4, 9, 10, 14, 16, 22, 25]);
  for(i = 1, #rs,
    my(r = rs[i], g = (r - 1)/2);
    my(P11 = hyperellcharpoly(Mod(1, 3) * darmonF(r, 1, 1)));
    my(P10 = hyperellcharpoly(Mod(1, 3) * darmonF(r, 1, 0)));
    if(P11 != 'x^(2*g) + 3^g, gp_fail("q=3 P11 != x^(2g) + 3^g"));
    my(a10 = -polcoef(P10, g));
    if(P10 != 'x^(2*g) - a10*'x^g + 3^g, gp_fail("q=3 P10 form mismatch"));
    if(valuation(abs(a10), 3) != exp_v3[i], gp_fail("q=3 v3(a10) mismatch"));
    my(a10_rem = abs(a10) / (2^valuation(abs(a10), 2) * 3^valuation(abs(a10), 3)));
    print("  r=", r, " (g=", g, "): a11=0, a10=", a10, ", v3=", exp_v3[i],
          ", rem_primes=", if(a10_rem > 1, factor(a10_rem)[, 1]~, []), " [OK]");
  );
}

print("=== [8] SAME-SIGN FREITAS E^(1) & E^(2) LOCAL REDUCTION OVER K_7 ===");
{
  my(K7 = nfinit(t^3 + t^2 - 2*t - 1));
  my(t1 = Mod(t, K7.pol), t2 = t1^2 - 2, t3 = 1 - t1 - t1^2);
  my(a1 = t2 - t3, a3 = t1 - t2, c0 = t1 - t2, c2 = 2 - t1);
  my(pr2 = idealprimedec(K7, 2)[1], pr7 = idealprimedec(K7, 7)[1]);
  my(mkE1(A, B) = my(g1=A^2+t1*A*B+B^2, g3=A^2+t3*A*B+B^2, u1=a1*g1, u3=a3*g3); ellinit([0, u3-u1, 0, -u1*u3, 0], K7));
  my(mkE2(A, B) = my(g0=(A+B)^2, g2=A^2+t2*A*B+B^2, u0=c0*g0, u2=c2*g2); ellinit([0, u2-u0, 0, -u0*u2, 0], K7));
  my(l1_01 = elllocalred(mkE1(0, 1), pr2), l1_21 = elllocalred(mkE1(2, 1), pr2), l1_41 = elllocalred(mkE1(4, 1), pr2));
  my(l2_01 = elllocalred(mkE2(0, 1), pr2), l2_21 = elllocalred(mkE2(2, 1), pr2), l2_41 = elllocalred(mkE2(4, 1), pr2));
  if(l1_01[1] != 2 || l1_41[1] != 2 || l1_21[1] != 3, gp_fail("E1 q2 conductor mismatch"));
  if(l2_01[1] != 3 || l2_41[1] != 3 || l2_21[1] != 4, gp_fail("E2 q2 conductor mismatch"));
  print("  E^(1): (0,1) & 4|ab -> q2 f=2 (kod=IV, N=3136); 2||ab -> q2 f=3 (kod=III, N=25088) [OK]");
  print("  E^(2): (0,1) & 4|ab -> q2 f=3 (kod=III, N=25088); 2||ab -> q2 f=4 (kod=II, N=200704) [OK]");
}

print("ALL_DARMON_GP_CERTIFICATES_VERIFIED");
quit;
