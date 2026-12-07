import Mathlib
import OeisA234963.Generated.Tables

/-!
# A compositeness checker that the Lean kernel can run

Everything the counterexample needs is in this file; the files in `Generated/` only apply it.

The numbers are `B = C(2N, N) - 1`, up to 224,900 bits. A reason for "`B` is not prime" is either

* a number `p` with `1 < p < B` and `p ∣ B` (`facRun`), or
* a failed Fermat test to base 2: `2^(B-1) ≢ 1 (mod B)` although `B > 2` (`fermat1`, or
  `fermatFirst`, `fermatMid`, ..., `fermatLast` when the test is cut into pieces).

## Writing for the kernel

The kernel evaluates `Nat.add`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`, shifts and comparisons
on numerals with GMP, and everything else by unfolding definitions. Three things keep that cheap:

* The loops are written with `Nat.rec` directly and call `Nat.mul` and friends by name. The
  equation compiler and the `+ * %` notation both unfold to the same thing, but through many more
  steps (measured: 29 µs per step against 4 µs).
* A running value is passed through `force`, which makes it a numeral before the next step.
* The kernel remembers every intermediate value until the declaration it is checking is finished:
  about 3.6 residues per modular squaring. A Fermat test for a 100,000-bit `B` would need 5 GB.
  So a long test is cut into pieces, each its own theorem; the residue at each cut is written
  out in the generated file, and the kernel recomputes every piece from the residue before it.
-/

namespace OeisA234963

/-- `force f x = f x`, but written so that the kernel evaluates `x` to a numeral before
calling `f`. -/
noncomputable def force {α : Type} (f : ℕ → α) (x : ℕ) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun t _ => f (Nat.succ t)) x

@[simp] theorem force_eq {α : Type} (f : ℕ → α) (x : ℕ) : force f x = f x := by cases x <;> rfl

/- ## The central binomial coefficient -/

/-- `(4n+2)(4n+6)⋯(4(n+s-1)+2)` -/
noncomputable def num (n s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun t ih => Nat.mul ih (Nat.add (Nat.mul 4 (Nat.add n t)) 2)) s

/-- `(n+1)(n+2)⋯(n+s)` -/
noncomputable def den (n s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun t ih => Nat.mul ih (Nat.succ (Nat.add n t))) s

theorem num_succ (n s : ℕ) : num n (s + 1) = num n s * (4 * (n + s) + 2) := rfl
theorem den_succ (n s : ℕ) : den n (s + 1) = den n s * (n + s + 1) := rfl

theorem den_pos (n s : ℕ) : 0 < den n s := by
  induction s with
  | zero => exact Nat.one_pos
  | succ s ih => rw [den_succ]; positivity

/-- `C(2(n+s), n+s) = C(2n, n) · num / den`, from `(m+1) C(2m+2, m+1) = 2(2m+1) C(2m, m)`. -/
theorem centralBinom_mul_den (n s : ℕ) :
    Nat.centralBinom (n + s) * den n s = Nat.centralBinom n * num n s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h := Nat.succ_mul_centralBinom_succ (n + s)
    rw [num_succ, den_succ, ← add_assoc]
    calc Nat.centralBinom (n + s + 1) * (den n s * (n + s + 1))
        = den n s * ((n + s + 1) * Nat.centralBinom (n + s + 1)) := by ring
      _ = den n s * (2 * (2 * (n + s) + 1) * Nat.centralBinom (n + s)) := by rw [h]
      _ = Nat.centralBinom (n + s) * den n s * (4 * (n + s) + 2) := by ring
      _ = Nat.centralBinom n * (num n s * (4 * (n + s) + 2)) := by rw [ih]; ring

theorem centralBinom_step (n s : ℕ) :
    Nat.centralBinom n * num n s / den n s = Nat.centralBinom (n + s) := by
  rw [← centralBinom_mul_den]; exact Nat.mul_div_cancel _ (den_pos n s)

/-- From `c = C(2n, n)` to `C(2(n + S·cnt), n + S·cnt)`, `S` steps at a time. -/
noncomputable def cbBig (S cnt : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ c => c)
    (fun _ ih n c => force (fun c' => force (fun n' => ih n' c') (Nat.add n S))
      (Nat.div (Nat.mul c (num n S)) (den n S))) cnt

theorem cbBig_succ (S cnt n c : ℕ) :
    cbBig S (cnt + 1) n c = cbBig S cnt (n + S) (c * num n S / den n S) := by
  rw [show cbBig S (cnt + 1) n c = force (fun c' => force (fun n' => cbBig S cnt n' c')
    (Nat.add n S)) (Nat.div (Nat.mul c (num n S)) (den n S)) from rfl, force_eq, force_eq]
  rfl

theorem cbBig_eq (S : ℕ) : ∀ cnt n, cbBig S cnt n (Nat.centralBinom n) = Nat.centralBinom (n + S * cnt) := by
  intro cnt
  induction cnt with
  | zero => intro n; rfl
  | succ cnt ih =>
    intro n
    rw [cbBig_succ, centralBinom_step, ih]
    congr 1; ring

/-- From `c = C(2n, n)` to `C(2(n+d), n+d)`. -/
noncomputable def cbAdv (c n d : ℕ) : ℕ :=
  force (fun c' => force (fun n' =>
      Nat.div (Nat.mul c' (num n' (Nat.mod d 64))) (den n' (Nat.mod d 64)))
    (Nat.add n (Nat.mul 64 (Nat.div d 64)))) (cbBig 64 (Nat.div d 64) n c)

theorem cbAdv_eq (n d : ℕ) : cbAdv (Nat.centralBinom n) n d = Nat.centralBinom (n + d) := by
  unfold cbAdv
  rw [force_eq, force_eq, cbBig_eq]
  show Nat.centralBinom (n + 64 * (d / 64)) * num (n + 64 * (d / 64)) (d % 64) /
    den (n + 64 * (d / 64)) (d % 64) = _
  rw [centralBinom_step, add_assoc, Nat.div_add_mod]

/-- `C(2N, N)` -/
noncomputable def cb (N : ℕ) : ℕ := cbAdv 1 0 N

theorem cb_eq (N : ℕ) : cb N = Nat.centralBinom N := by
  have := cbAdv_eq 0 N
  rwa [Nat.centralBinom_zero, zero_add] at this

/-- The number in the conjecture, as a function of `N = σ(k) + φ(m)/2`. -/
def Bn (N : ℕ) : ℕ := Nat.centralBinom N - 1

/-- `C(2N, N) - 1` is not prime. -/
def Comp (N : ℕ) : Prop := ¬ (Bn N).Prime

/-- Run `f B (B - 1)` with `B = C(2N, N) - 1` as numerals. -/
noncomputable def withB (N : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  force (fun c => force (fun B => force (fun e => f B e) (Nat.pred B)) (Nat.pred c)) (cb N)

theorem withB_eq (N : ℕ) (f : ℕ → ℕ → Bool) : withB N f = f (Bn N) (Bn N - 1) := by
  unfold withB
  rw [force_eq, force_eq, force_eq, cb_eq]; rfl

/- ## Prime factors -/

/-- For each `(N, p)` in the list, in increasing order of `N`: `1 < p < B` and `p ∣ B`, where
`B = C(2N, N) - 1`. The binomial coefficient is carried along from one `N` to the next. -/
noncomputable def facRun : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (N, p) :: t, n, c =>
    force (fun c' => Nat.ble n N && (Nat.blt 1 p && (Nat.blt p (Nat.pred c') &&
      (Nat.beq (Nat.mod (Nat.pred c') p) 0 && facRun t N c')))) (cbAdv c n (Nat.sub N n))

theorem comp_of_dvd {N p : ℕ} (h1 : 1 < p) (h2 : p < Bn N) (h3 : p ∣ Bn N) : Comp N := by
  intro hp
  rcases (Nat.dvd_prime hp).1 h3 with h | h <;> omega

theorem facRun_spec : ∀ (l : List (ℕ × ℕ)) (n : ℕ), facRun l n (Nat.centralBinom n) = true →
    ∀ x ∈ l, Comp x.1 := by
  intro l
  induction l with
  | nil => intro n _ x hx; simp at hx
  | cons a t ih =>
    obtain ⟨N, p⟩ := a
    intro n h x hx
    simp only [facRun, force_eq, Bool.and_eq_true] at h
    obtain ⟨hn, h1, h2, h3, h4⟩ := h
    have hn' : n ≤ N := Nat.le_of_ble_eq_true hn
    have hc : cbAdv (Nat.centralBinom n) n (Nat.sub N n) = Nat.centralBinom N := by
      rw [cbAdv_eq]; congr 1; exact Nat.add_sub_cancel' hn'
    rw [hc] at h2 h3 h4
    rcases List.mem_cons.1 hx with rfl | hx
    · exact comp_of_dvd (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
        (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3))
    · exact ih N h4 x hx

/- ## Fermat tests -/

/-- `a ↦ a^2 % B`, `c` times. The values are not forced one by one: the caller forces the result,
and the kernel then works inwards through at most `c` nested squarings. -/
noncomputable def sq (B c : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun _ ih a => ih (Nat.mod (Nat.mul a a) B)) c

theorem sq_modEq (B : ℕ) : ∀ c a, sq B c a ≡ a ^ 2 ^ c [MOD B] := by
  intro c
  induction c with
  | zero => intro a; simp [sq, Nat.ModEq]
  | succ c ih =>
    intro a
    show sq B c (a * a % B) ≡ _ [MOD B]
    refine (ih _).trans ?_
    have h : a * a % B ≡ a * a [MOD B] := Nat.mod_modEq _ _
    calc (a * a % B) ^ 2 ^ c ≡ (a * a) ^ 2 ^ c [MOD B] := h.pow _
      _ = a ^ 2 ^ (c + 1) := by rw [← pow_two, ← pow_mul, pow_succ, mul_comm]

/-- The digits `i0 + c - 1, …, i0` of the exponent `e` in base `2^K`, from the top: each step is
`a ↦ a^(2^K) · 2^digit % B`, that is `K` squarings and a shift. -/
noncomputable def powSeg (K B e i0 c : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
    (fun t ih a => force ih (Nat.mod (Nat.shiftLeft (sq B K a)
      (Nat.mod (Nat.shiftRight e (Nat.mul K (Nat.add i0 t))) (Nat.pow 2 K))) B)) c

theorem powSeg_succ (K B e i0 c a : ℕ) : powSeg K B e i0 (c + 1) a =
    powSeg K B e i0 c (sq B K a * 2 ^ (e / 2 ^ (K * (i0 + c)) % 2 ^ K) % B) := by
  rw [show powSeg K B e i0 (c + 1) a = force (powSeg K B e i0 c) (Nat.mod (Nat.shiftLeft (sq B K a)
    (Nat.mod (Nat.shiftRight e (Nat.mul K (Nat.add i0 c))) (Nat.pow 2 K))) B) from rfl, force_eq]
  show powSeg K B e i0 c ((sq B K a <<< (e >>> (K * (i0 + c)) % 2 ^ K)) % B) = _
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

theorem powSeg_modEq (K B e i0 : ℕ) : ∀ c a,
    powSeg K B e i0 c a ≡ a ^ 2 ^ (K * c) * 2 ^ (e / 2 ^ (K * i0) % 2 ^ (K * c)) [MOD B] := by
  intro c
  induction c with
  | zero => intro a; simp [powSeg, Nat.ModEq, Nat.mod_one]
  | succ c ih =>
    intro a
    rw [powSeg_succ]
    refine (ih _).trans ?_
    set d := e / 2 ^ (K * (i0 + c)) % 2 ^ K with hd
    set E := e / 2 ^ (K * i0) with hE
    have h1 : sq B K a * 2 ^ d % B ≡ a ^ 2 ^ K * 2 ^ d [MOD B] :=
      (Nat.mod_modEq _ _).trans ((sq_modEq B K a).mul_right _)
    have hdE : d = E / 2 ^ (K * c) % 2 ^ K := by
      rw [hd, hE, Nat.div_div_eq_div_mul, ← pow_add, mul_add]
    have hsplit : E % 2 ^ (K * (c + 1)) = E % 2 ^ (K * c) + 2 ^ (K * c) * d := by
      rw [hdE, mul_add, mul_one, pow_add, Nat.mod_mul]
    calc (sq B K a * 2 ^ d % B) ^ 2 ^ (K * c) * 2 ^ (E % 2 ^ (K * c))
        ≡ (a ^ 2 ^ K * 2 ^ d) ^ 2 ^ (K * c) * 2 ^ (E % 2 ^ (K * c)) [MOD B] :=
          (h1.pow _).mul_right _
      _ = a ^ 2 ^ (K * (c + 1)) * 2 ^ (E % 2 ^ (K * (c + 1))) := by
          rw [hsplit, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, mul_assoc, ← pow_add,
            mul_add, mul_one, add_comm (K * c) K, mul_comm d, add_comm (2 ^ (K * c) * d)]

/-- `a` is `2^(e >> K·i)` mod `B`, for `B = C(2N, N) - 1` and `e = B - 1`: the residue of the
Fermat test after the exponent digits with index `≥ i`. -/
def Reach (K N i a : ℕ) : Prop := a ≡ 2 ^ ((Bn N - 1) / 2 ^ (K * i)) [MOD Bn N]

theorem reach_step {K N hi lo a : ℕ} (hle : lo ≤ hi) (h : Reach K N hi a) :
    Reach K N lo (powSeg K (Bn N) (Bn N - 1) lo (hi - lo) a) := by
  unfold Reach at *
  refine (powSeg_modEq K (Bn N) (Bn N - 1) lo (hi - lo) a).trans ?_
  set E := (Bn N - 1) / 2 ^ (K * lo) with hE
  have hhi : (Bn N - 1) / 2 ^ (K * hi) = E / 2 ^ (K * (hi - lo)) := by
    rw [hE, Nat.div_div_eq_div_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' hle]
  rw [hhi] at h
  calc a ^ 2 ^ (K * (hi - lo)) * 2 ^ (E % 2 ^ (K * (hi - lo)))
      ≡ (2 ^ (E / 2 ^ (K * (hi - lo)))) ^ 2 ^ (K * (hi - lo)) * 2 ^ (E % 2 ^ (K * (hi - lo)))
        [MOD Bn N] := (h.pow _).mul_right _
    _ = 2 ^ E := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem reach_top {K N D : ℕ} (h : Bn N - 1 < 2 ^ (K * D)) : Reach K N D 1 := by
  unfold Reach
  rw [Nat.div_eq_of_lt h, pow_zero]

/-- Fermat's little theorem: if the test ends on a residue other than 1, `B` is not prime. -/
theorem comp_of_reach {K N a : ℕ} (h : Reach K N 0 a) (h2 : 2 < Bn N) (hne : a % Bn N ≠ 1) :
    Comp N := by
  intro hp
  unfold Reach at h
  rw [mul_zero, pow_zero, Nat.div_one] at h
  have hcop : Nat.Coprime 2 (Bn N) :=
    (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have h1 : 2 ^ (Bn N - 1) ≡ 1 [MOD Bn N] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  have h3 : a % Bn N = 1 % Bn N := h.trans h1
  rw [Nat.mod_eq_of_lt (by omega : 1 < Bn N)] at h3
  exact hne h3

/-- A middle piece: from the residue `a` at digit `hi` to the residue `b` at digit `lo`. -/
noncomputable def fermatMid (K N hi lo a b : ℕ) : Bool :=
  withB N fun B e => Nat.ble lo hi && Nat.beq (powSeg K B e lo (Nat.sub hi lo) a) b

/-- The first piece: the exponent has at most `D` digits, and the residue at digit `lo` is `b`. -/
noncomputable def fermatFirst (K N D lo b : ℕ) : Bool :=
  withB N fun B e => Nat.blt e (Nat.pow 2 (Nat.mul K D)) &&
    (Nat.ble lo D && Nat.beq (powSeg K B e lo (Nat.sub D lo) 1) b)

/-- The last piece: from the residue `a` at digit `hi` to the end, where the residue is not 1. -/
noncomputable def fermatLast (K N hi a : ℕ) : Bool :=
  withB N fun B e => Nat.blt 2 B && !(Nat.beq (Nat.mod (powSeg K B e 0 hi a) B) 1)

/-- A whole test in one piece. -/
noncomputable def fermat1 (K N D : ℕ) : Bool :=
  withB N fun B e => Nat.blt e (Nat.pow 2 (Nat.mul K D)) &&
    (Nat.blt 2 B && !(Nat.beq (Nat.mod (powSeg K B e 0 D 1) B) 1))

theorem reach_of_fermatMid {K N hi lo a b : ℕ} (h : fermatMid K N hi lo a b = true)
    (ha : Reach K N hi a) : Reach K N lo b := by
  rw [fermatMid, withB_eq, Bool.and_eq_true] at h
  obtain ⟨hle, hb⟩ := h
  rw [← Nat.eq_of_beq_eq_true hb]; exact reach_step (Nat.le_of_ble_eq_true hle) ha

theorem reach_of_fermatFirst {K N D lo b : ℕ} (h : fermatFirst K N D lo b = true) :
    Reach K N lo b := by
  rw [fermatFirst, withB_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hD, hle, hb⟩ := h
  rw [← Nat.eq_of_beq_eq_true hb]
  exact reach_step (Nat.le_of_ble_eq_true hle) (reach_top (Nat.le_of_ble_eq_true hD))

theorem comp_of_fermatLast {K N hi a : ℕ} (h : fermatLast K N hi a = true)
    (ha : Reach K N hi a) : Comp N := by
  rw [fermatLast, withB_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h2, hne⟩ := h
  exact comp_of_reach (reach_step (Nat.zero_le hi) ha) (Nat.le_of_ble_eq_true h2)
    (Nat.ne_of_beq_eq_false hne)

theorem comp_of_fermat1 {K N D : ℕ} (h : fermat1 K N D = true) : Comp N := by
  rw [fermat1, withB_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hD, h2, hne⟩ := h
  exact comp_of_reach (reach_step (Nat.zero_le D) (reach_top (Nat.le_of_ble_eq_true hD)))
    (Nat.le_of_ble_eq_true h2) (Nat.ne_of_beq_eq_false hne)

/- ## Lists of reasons -/

/-- `P` holds for every member of the list (a conjunction, so that a proof is a tuple). -/
def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: t => P a ∧ AllP P t

theorem AllP.mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllP P l → ∀ a ∈ l, P a
  | [], _, a, ha => by simp at ha
  | b :: t, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact AllP.mem h.2 a ha

theorem getD_mem_or_nil {α : Type} (l : List (List α)) (i : ℕ) :
    l.getD i [] ∈ l ∨ l.getD i [] = [] := by
  by_cases h : i < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (by omega)

/-- `N` is in the table: block `N / 256` of the factor table or of the Fermat table lists it. -/
def isCertIn (fac : List (List (ℕ × ℕ))) (fer : List (List ℕ)) (N : ℕ) : Bool :=
  ((fac.getD (N / 256) []).any fun x => x.1 == N) || (fer.getD (N / 256) []).contains N

theorem comp_of_isCertIn {fac : List (List (ℕ × ℕ))} {fer : List (List ℕ)}
    (hfac : AllP (fun l => facRun l 0 1 = true) fac) (hfer : AllP (AllP Comp) fer) {N : ℕ}
    (h : isCertIn fac fer N = true) : Comp N := by
  unfold isCertIn at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨x, hx, hxN⟩ := List.any_eq_true.1 h
    have hN : x.1 = N := by simpa using hxN
    rcases getD_mem_or_nil fac (N / 256) with hm | hm
    · have hrun := AllP.mem hfac _ hm
      rw [← Nat.centralBinom_zero] at hrun
      exact hN ▸ facRun_spec _ 0 hrun x hx
    · rw [hm] at hx; simp at hx
  · have hx : N ∈ fer.getD (N / 256) [] := by simpa using h
    rcases getD_mem_or_nil fer (N / 256) with hm | hm
    · exact AllP.mem (AllP.mem hfer _ hm) N hx
    · rw [hm] at hx; simp at hx

/- ## The sum of divisors and Euler's totient by table, checked by recurrences -/

/-- Table lookup for the sum of divisors (`Generated/TableSpec.lean` proves `sigT m = σ(m)`). -/
def sigT (m : ℕ) : ℕ := (sigBlocks.getD (m / 128) []).getD (m % 128) 0
/-- Table lookup for Euler's totient (`Generated/TableSpec.lean` proves `phiT m = φ(m)`). -/
def phiT (m : ℕ) : ℕ := (phiBlocks.getD (m / 128) []).getD (m % 128) 0
/-- Table lookup for a prime factor of `m`. -/
def spfT (m : ℕ) : ℕ := (spfBlocks.getD (m / 128) []).getD (m % 128) 0

/-- Trial division: no `d` with `2 ≤ d`, `d * d ≤ p` divides `p` (complete for `p < 209^2`). -/
def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 209).all fun d => decide (d < 2) || decide (p < d * d) || (p % d != 0)

theorem prime_of_trialPrime {p : ℕ} (hb : p < 209 * 209) (h : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.1 hms
  have hm : m < 209 := by nlinarith
  rcases hall m hm with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-- The sum of the divisors of `n`, as it is written in the conjecture. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem sigma_eq (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n := by
  rw [sigma, ArithmeticFunction.sigma_one_apply]

theorem sigma_prime_pow_mul {p : ℕ} (hp : p.Prime) (i : ℕ) {s : ℕ} (hs : ¬ p ∣ s) :
    sigma (p ^ i * s) = (∑ k ∈ Finset.range (i + 1), p ^ k) * sigma s := by
  have hcop : Nat.Coprime (p ^ i) s := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hs)
  rw [sigma_eq, sigma_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]

/-- `σ(pr) = (p + 1) σ(r)` if the prime `p` does not divide `r`. -/
theorem sigma_mul_of_not_dvd {p r : ℕ} (hp : p.Prime) (h : ¬ p ∣ r) :
    sigma (p * r) = (p + 1) * sigma r := by
  have := sigma_prime_pow_mul hp 1 h
  rw [pow_one] at this
  rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

/-- `σ(pr) + p σ(r/p) = (p + 1) σ(r)` if the prime `p` divides `r > 0`. -/
theorem sigma_mul_of_dvd {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (h : p ∣ r) :
    sigma (p * r) + p * sigma (r / p) = (p + 1) * sigma r := by
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr p hp.ne_one
  obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := by
    rcases e with _ | a
    · rw [pow_zero, one_mul] at h; exact absurd h hs
    · exact ⟨a, rfl⟩
  have h1 : p * (p ^ (a + 1) * s) = p ^ (a + 2) * s := by ring
  have h2 : p ^ (a + 1) * s / p = p ^ a * s := by
    rw [pow_succ, mul_comm (p ^ a) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [h1, h2, sigma_prime_pow_mul hp _ hs, sigma_prime_pow_mul hp _ hs, sigma_prime_pow_mul hp _ hs,
    Finset.sum_range_succ _ (a + 2), Finset.sum_range_succ _ (a + 1)]
  ring

/-- The recurrences that pin down the tables at `m ≥ 2`: with `p = spfT m` a prime factor and
`r = m / p`,
`φ(m) = p φ(r)` and `σ(m) + p σ(r/p) = (p + 1) σ(r)` if `p ∣ r`;
`φ(m) = (p - 1) φ(r)` and `σ(m) = (p + 1) σ(r)` otherwise. -/
noncomputable def tabOK (m : ℕ) : Bool :=
  force (fun p => trialPrime p && (m % p == 0) &&
    (bif m / p % p == 0 then
      (phiT m == p * phiT (m / p)) && (sigT m + p * sigT (m / p / p) == (p + 1) * sigT (m / p))
    else
      (phiT m == (p - 1) * phiT (m / p)) && (sigT m == (p + 1) * sigT (m / p)))) (spfT m)

theorem tables_eq_of_tabOK {B : ℕ} (hB : B ≤ 209 * 209) (h0 : phiT 0 = 0 ∧ sigT 0 = 0)
    (h1 : phiT 1 = 1 ∧ sigT 1 = 1) (hall : ∀ m, 2 ≤ m → m < B → tabOK m = true) :
    ∀ m, m < B → phiT m = m.totient ∧ sigT m = sigma m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · interval_cases m
      · simpa [sigma] using h0
      · simpa [sigma] using h1
    · have h := hall m hge hm
      simp only [tabOK, force_eq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨htp, hdiv⟩, hrec⟩ := h
      set p := spfT m with hpdef
      have hpdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hple : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
      have hp : p.Prime := prime_of_trialPrime (by omega) htp
      have hmr : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
      have hrlt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
      have hrpos : m / p ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmr; omega
      obtain ⟨hr1, hr2⟩ := ih (m / p) hrlt (by omega)
      by_cases hd : m / p % p = 0
      · rw [show (m / p % p == 0) = true from beq_iff_eq.2 hd, cond_true, Bool.and_eq_true,
          beq_iff_eq, beq_iff_eq] at hrec
        have hdvd : p ∣ m / p := Nat.dvd_of_mod_eq_zero hd
        have hrr : m / p / p < m := lt_of_le_of_lt (Nat.div_le_self _ _) hrlt
        obtain ⟨-, hrr2⟩ := ih (m / p / p) hrr (by omega)
        constructor
        · rw [hrec.1, hr1]
          conv_rhs => rw [← hmr]
          exact (Nat.totient_mul_of_prime_of_dvd hp hdvd).symm
        · have hs := sigma_mul_of_dvd hp hrpos hdvd
          rw [hmr] at hs
          have := hrec.2
          rw [hr2, hrr2] at this
          omega
      · rw [show (m / p % p == 0) = false from beq_eq_false_iff_ne.2 hd, cond_false,
          Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hrec
        have hnd : ¬ p ∣ m / p := fun hdvd => hd (Nat.mod_eq_zero_of_dvd hdvd)
        constructor
        · rw [hrec.1, hr1]
          conv_rhs => rw [← hmr]
          exact (Nat.totient_mul_of_prime_of_not_dvd hp hnd).symm
        · rw [hrec.2, hr2]
          conv_rhs => rw [← hmr]
          exact (sigma_mul_of_not_dvd hp hnd).symm

/-- The conjecture's number at `n = k + m` is `C(2N, N) - 1` with `N = σ(k) + φ(m)/2`. -/
theorem choose_eq_Bn {k m : ℕ} (hm : 2 < m) :
    Nat.choose (2 * (∑ d ∈ k.divisors, d) + Nat.totient m) ((∑ d ∈ k.divisors, d) + Nat.totient m / 2) - 1
      = Bn (sigma k + Nat.totient m / 2) := by
  obtain ⟨t, ht⟩ := (Nat.totient_even hm).two_dvd
  rw [Bn, Nat.centralBinom, sigma, ht, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), mul_add]

end OeisA234963
