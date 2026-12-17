/- Intrinsic Geometry of Profile Bodies, v3. Lean 4.19.0 + Mathlib v4.19.0.
   Formal proofs for Proposition 4.2, Theorem 5.1 and Corollary 5.5. -/
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-! ## Bodies -/
/- Version 3, Section 5. A body is represented by its unique lower boundary.
   We use numerical order internally (reverse inclusion on both sides). -/
noncomputable section
namespace Shift
def step (n : ℕ) : ℝ := (1/2:ℝ)^n
lemma spos (n : ℕ) : 0 < step n := by unfold step; positivity
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

inductive Profile (X : Type) [MetricSpace X] : (X → ℝ) → Prop
| pt (x : X) : Profile X (dist x)
| join {f g} : Profile X f → Profile X g → Profile X (fun z => max (f z) (g z))
| add {f} (n : ℕ) : Profile X f → Profile X (fun z => f z + step n)

abbrev Body (X : Type) [MetricSpace X] := {f : X → ℝ // Profile X f}
def point (x : X) : Body X := ⟨_, .pt x⟩
def R (n : ℕ) (b : Body X) : Body X := ⟨_, .add n b.property⟩
def epi (b : Body X) : Set (X × ℝ) := {p | b.val p.1 ≤ p.2}
theorem reverse_epi {a b : Body X} : epi b ⊆ epi a ↔ a ≤ b := by
  constructor
  · intro h z
    exact @h (z,b.val z) (le_refl (b.val z))
  · intro h z hz
    exact le_trans (h z.1) hz

structure Iso (I : Set ℕ) (X Y : Type) [MetricSpace X] [MetricSpace Y] where
  e : Body X ≃o Body Y
  comm : ∀ n ∈ I, ∀ b, e (R n b) = R n (e b)

lemma dominates (b : Body X) : ∃ x : X, point x ≤ b := by
  obtain ⟨f,h⟩ := b
  change ∃ x, dist x ≤ f
  induction h with
  | pt x => exact ⟨x,le_rfl⟩
  | join _ _ ih _ =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨x,fun z => le_trans (hx z) (le_max_left _ _)⟩
  | add n _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨x,fun z => le_trans (hx z) (le_add_of_nonneg_right (spos n).le)⟩

lemma pt_eq {x y : X} (h : point x ≤ point y) : x=y := by
  have a : dist x y ≤ dist y y := h y
  rw [dist_self] at a
  exact dist_eq_zero.mp (le_antisymm a dist_nonneg)

lemma minimal (x : X) (b : Body X) (h : b ≤ point x) : point x ≤ b := by
  obtain ⟨y,hy⟩ := dominates b
  rwa [pt_eq (hy.trans h)] at hy

lemma hasPoint (e : Body X ≃o Body Y) (x : X) : ∃ y, e (point x) = point y := by
  obtain ⟨y,h⟩ := dominates (e (point x))
  have a := e.symm.monotone h
  rw [e.symm_apply_apply] at a
  have k := e.monotone (minimal x _ a)
  rw [e.apply_symm_apply] at k
  exact ⟨y, le_antisymm k h⟩

def pts (e : Body X ≃o Body Y) : X ≃ Y where
  toFun x := (hasPoint e x).choose
  invFun y := (hasPoint e.symm y).choose
  left_inv x := by
    apply pt_eq
    rw [← (hasPoint e.symm _).choose_spec, ← (hasPoint e x).choose_spec,
      e.symm_apply_apply]
  right_inv y := by
    apply pt_eq
    rw [← (hasPoint e _).choose_spec, ← (hasPoint e.symm y).choose_spec,
      e.apply_symm_apply]

lemma it_val (n k : ℕ) (b : Body X) (z : X) :
    ((R n)^[k] b).val z = b.val z + k * step n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((R n)^[k] b).val z + step n = _
    rw [ih, Nat.cast_succ]; ring

lemma test (x y : X) (n k : ℕ) :
    point x ≤ (R n)^[k] (point y) ↔ dist x y ≤ k * step n := by
  constructor
  · intro h
    have a : dist x y ≤ ((R n)^[k] (point y)).val y := h y
    rw [it_val] at a
    simpa [point] using a
  · intro h z
    change dist x z ≤ ((R n)^[k] (point y)).val z
    rw [it_val]
    change _ ≤ dist y z + _
    linarith [dist_triangle x y z]

lemma separate {I : Set ℕ} (hi : I.Infinite) {a b : ℝ}
    (ha : 0 ≤ a) (h : a < b) : ∃ n ∈ I, ∃ k : ℕ, a ≤ k * step n ∧ (k:ℝ) * step n < b := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (show (1/2:ℝ)<1 by norm_num)
  obtain ⟨n,hn,hmn⟩ := hi.exists_gt m
  have sn : step n < b-a := lt_of_le_of_lt
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hmn.le) hm
  have sp := spos n
  refine ⟨n,hn,⌊a / step n⌋₊+1,?_⟩
  rw [Nat.cast_succ]
  constructor
  · exact ((div_lt_iff₀ sp).mp (Nat.lt_floor_add_one _)).le
  · have l := (le_div_iff₀ sp).mp (Nat.floor_le (div_nonneg ha sp.le))
    linarith

theorem positive {I : Set ℕ} (hi : I.Infinite) (f : Iso I X Y) :
    Isometry (pts f.e) := by
  apply Isometry.of_dist_eq
  intro x y
  have cuts (n : ℕ) (hn : n ∈ I) (k : ℕ) :
      dist (pts f.e x) (pts f.e y) ≤ k * step n ↔ dist x y ≤ k * step n := by
    rw [← test, ← test]
    have c : Function.Semiconj f.e (R n) (R n) := f.comm n hn
    have u : f.e (point x) = point (pts f.e x) := (hasPoint f.e x).choose_spec
    have v : f.e (point y) = point (pts f.e y) := (hasPoint f.e y).choose_spec
    rw [← u, ← v, ← c.iterate_right k (point y), f.e.le_iff_le]
  rcases lt_trichotomy (dist (pts f.e x) (pts f.e y)) (dist x y) with h|h|h
  · obtain ⟨n,hn,k,a,b⟩ := separate hi dist_nonneg h
    exact False.elim (not_le.mpr b ((cuts n hn k).mp a))
  · exact h
  · obtain ⟨n,hn,k,a,b⟩ := separate hi dist_nonneg h
    exact False.elim (not_le.mpr b ((cuts n hn k).mpr a))

theorem preserves {I : Set ℕ} (hi : I.Infinite) (f : Iso I X Y) :
    CompleteSpace X ↔ CompleteSpace Y :=
  (IsometryEquiv.mk (pts f.e) (positive hi f)).completeSpace_iff
end Shift
end

/-! ## Seqs -/
noncomputable section
namespace Shift
open Filter Topology
abbrev Seq := ℕ → ℝ
abbrev B := BoundedContinuousFunction ℕ ℝ
def C (x : Seq) : Prop := ∃ a, Tendsto x atTop (𝓝 a)
def D : AddSubgroup ℝ := AddSubgroup.closure (Set.range step)
lemma stepD (n : ℕ) : step n ∈ D := AddSubgroup.subset_closure ⟨n,rfl⟩
def clip (t : ℝ) := min 1 (max 0 t)
def testSeq (x : Seq) (a : ℝ) : Seq := fun j => clip (((j:ℝ)+1)*(x j-a))
def Y (x : Seq) : Prop := ∃ a, Tendsto x atTop (𝓝 a) ∧ (a ∈ D → C (testSeq x a))
abbrev Sp (P : Seq → Prop) := {x : B // P x}
def seq {P : Seq → Prop} (x : Sp P) : Seq := x.val
lemma sp_ext {P : Seq → Prop} {x y : Sp P} (h : ∀ n, seq x n = seq y n) : x = y :=
  Subtype.ext (BoundedContinuousFunction.ext h)
lemma bounded {x : Seq} (h : C x) : ∃ b : B, (b : Seq) = x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨M,hM⟩ := Metric.isBounded_iff.mp (Metric.isBounded_range_of_tendsto x ha)
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨x,continuous_of_discreteTopology⟩ M
    (fun i j => hM ⟨i,rfl⟩ ⟨j,rfl⟩), rfl⟩

lemma Cclosed : IsClosed {x : B | C x} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply cauchySeq_tendsto_of_complete (u := (x : Seq))
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨b,⟨a,ha⟩,hb⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by linarith)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (ε/3) (by linarith)
  refine ⟨N,fun i hi j hj => ?_⟩
  have k (l : ℕ) : dist (x l) (b l) < ε/3 :=
    lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) hb
  have t := k j
  rw [dist_comm] at t
  exact lt_of_le_of_lt (dist_triangle (x i) (b i) (x j))
    (by linarith [k i,hN i hi j hj,dist_triangle (b i) (b j) (x j)])

theorem Ccomplete : CompleteSpace (Sp C) := Cclosed.completeSpace_coe

lemma eventualY {x : Seq} {a : ℝ} (h : ∀ᶠ j in atTop, x j = a) : Y x := by
  refine ⟨a,tendsto_const_nhds.congr' (EventuallyEq.symm h),fun _ => ⟨0,?_⟩⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with j hj
  simp [testSeq,hj,clip]

lemma YC {x : Seq} (h : Y x) : C x := by
  obtain ⟨a,ha,_⟩ := h
  exact ⟨a,ha⟩

theorem Ydense : closure {x : B | Y x} = {x : B | C x} := by
  apply le_antisymm (closure_minimal (fun _ h => YC h) Cclosed)
  rintro x ⟨a,ha⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ha (ε/2) (by linarith)
  let y : Seq := fun j => if j < N then x j else a
  have hy : Y y := eventualY (a:=a) (by filter_upwards [eventually_ge_atTop N] with j hj; simp [y,not_lt.mpr hj])
  obtain ⟨b,hb⟩ := bounded (YC hy)
  refine ⟨b,show Y (b : Seq) by rwa [hb],lt_of_le_of_lt ?_ (show ε/2 < ε by linarith)⟩
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro j
  rw [congrFun hb j]
  dsimp [y]
  split
  · simpa using (show (0:ℝ) ≤ ε/2 by linarith)
  · exact (hN j (by omega)).le

def missing : Seq := fun j => if Even j then 1/((j:ℝ)+1) else 0
lemma missing_lim : Tendsto missing atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
  · intro j; unfold missing; split <;> positivity
  · intro j; unfold missing; split
    · exact le_rfl
    · positivity

lemma missingY : ¬ Y missing := by
  rintro ⟨a,ha,h⟩
  have e := tendsto_nhds_unique ha missing_lim
  subst a
  obtain ⟨b,hb⟩ := h D.zero_mem
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hb.cauchySeq 1 one_pos
  have he : Even (2*N) := ⟨N,by omega⟩
  have ho : ¬ Even (2*N+1) := by simp [he]
  have t := hN (2*N) (by omega) (2*N+1) (by omega)
  have nz : (↑(2*N) : ℝ)+1 ≠ 0 := by positivity
  simp only [testSeq,missing,if_pos he,if_neg ho,sub_zero,mul_zero,
    one_div,mul_inv_cancel₀ nz] at t
  norm_num [clip, Real.dist_eq] at t

theorem Yincomplete : ¬ CompleteSpace (Sp Y) := by
  intro h
  have hc := ((completeSpace_coe_iff_isComplete (s:={x : B | Y x})).mp h).isClosed
  obtain ⟨b,hb⟩ := bounded (x:=missing) ⟨0,missing_lim⟩
  have t : b ∈ closure {x : B | Y x} := by
    rw [Ydense]; exact ⟨0,by rw [hb]; exact missing_lim⟩
  rw [hc.closure_eq] at t
  exact missingY (hb ▸ (show Y (b : Seq) from t) : Y missing)
end Shift
end

/-! ## Boxes -/
noncomputable section
namespace Shift
open Filter Topology
structure Stable (P : Seq → Prop) : Prop where
  conv : ∀ {x}, P x → C x
  constTail : ∀ {x a}, (∀ᶠ j in atTop, x j = a) → P x
  move : ∀ {x r}, P x → r ∈ D → P (fun j => x j + r)
  lo : ∀ {x y}, P x → P y → P (fun j => min (x j) (y j))
  hi : ∀ {x y}, P x → P y → P (fun j => max (x j) (y j))

theorem stableC : Stable C where
  conv := id
  constTail h := YC (eventualY h)
  move := by rintro x r ⟨a,ha⟩ _; exact ⟨a+r,ha.add tendsto_const_nhds⟩
  lo := by rintro x y ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨_,ha.min hb⟩
  hi := by rintro x y ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨_,ha.max hb⟩

lemma Ycongr {x y : Seq} (hx : Y x) (h : x =ᶠ[atTop] y) : Y y := by
  obtain ⟨a,ha,b⟩ := hx
  refine ⟨a,ha.congr' h,fun d => ?_⟩
  obtain ⟨l,hl⟩ := b d
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [h] with j hj
  simp [testSeq,hj]

lemma clipmono : Monotone clip := by
  intro x y h; unfold clip; gcongr

theorem stableY : Stable Y where
  conv := YC
  constTail := eventualY
  move := by
    rintro x r ⟨a,ha,t⟩ d
    refine ⟨a+r,ha.add tendsto_const_nhds,fun h => ?_⟩
    have z := t (by simpa using D.sub_mem h d)
    unfold testSeq at *; simpa only [add_sub_add_right_eq_sub] using z
  lo := by
    rintro x y ⟨a,ha,t⟩ ⟨b,hb,u⟩
    rcases lt_trichotomy a b with l|e|l
    · apply Ycongr (x:=x) ⟨a,ha,t⟩
      filter_upwards [ha.eventually_lt hb l] with j hj using (min_eq_left hj.le).symm
    · subst b
      refine ⟨a,by simpa using ha.min hb,fun d => ?_⟩
      have eq : testSeq (fun j => min (x j) (y j)) a =
          fun j => min (testSeq x a j) (testSeq y a j) := by
        funext j
        have mono : Monotone (fun z : ℝ => clip (((j:ℝ)+1)*(z-a))) := by
          intro i k h; apply clipmono; gcongr
        exact mono.map_min
      rw [eq]; exact stableC.lo (t d) (u d)
    · apply Ycongr (x:=y) ⟨b,hb,u⟩
      filter_upwards [hb.eventually_lt ha l] with j hj using (min_eq_right hj.le).symm
  hi := by
    rintro x y ⟨a,ha,t⟩ ⟨b,hb,u⟩
    rcases lt_trichotomy a b with l|e|l
    · apply Ycongr (x:=y) ⟨b,hb,u⟩
      filter_upwards [ha.eventually_lt hb l] with j hj using (max_eq_right hj.le).symm
    · subst b
      refine ⟨a,by simpa using ha.max hb,fun d => ?_⟩
      have eq : testSeq (fun j => max (x j) (y j)) a =
          fun j => max (testSeq x a j) (testSeq y a j) := by
        funext j
        have mono : Monotone (fun z : ℝ => clip (((j:ℝ)+1)*(z-a))) := by
          intro i k h; apply clipmono; gcongr
        exact mono.map_max
      rw [eq]; exact stableC.hi (t d) (u d)
    · apply Ycongr (x:=x) ⟨a,ha,t⟩
      filter_upwards [hb.eventually_lt ha l] with j hj using (max_eq_left hj.le).symm

variable {P : Seq → Prop}
lemma make (s : Stable P) {x : Seq} (h : P x) : ∃ a : Sp P, seq a = x := by
  obtain ⟨b,hb⟩ := bounded (s.conv h)
  exact ⟨⟨b,by rwa [hb]⟩,hb⟩

-- The endpoints encode every sublevel test, including at negative heights.
structure Box (P : Seq → Prop) where
  l : Seq
  u : Seq
  pl : P l
  pu : P u
  lu : l ≤ u

def Fits (b : Box P) (f : Sp P → ℝ) : Prop :=
  ∀ z r, f z ≤ r ↔ ∀ j, seq z j - b.l j ≤ r ∧ b.u j - seq z j ≤ r

def Box.expand (s : Stable P) (b : Box P) (n : ℕ) : Box P :=
  ⟨fun j => b.l j + -step n, fun j => b.u j + step n,
    s.move b.pl (D.neg_mem (stepD n)), s.move b.pu (stepD n),
    fun j => by dsimp; linarith [b.lu j, spos n]⟩

lemma fitsR (s : Stable P) {b : Box P} {f : Sp P → ℝ} (h : Fits b f) (n : ℕ) :
    Fits (b.expand s n) (fun z => f z + step n) := by
  intro z r
  rw [← le_sub_iff_add_le, h]
  apply forall_congr'
  intro j
  simp only [Box.expand]
  constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith

lemma distTest (x z : Sp P) (r : ℝ) :
    dist x z ≤ r ↔ ∀ j, seq z j - seq x j ≤ r ∧ seq x j - seq z j ≤ r := by
  change dist x.val z.val ≤ r ↔ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  apply forall_congr'
  intro j
  rw [Real.dist_eq,abs_le]
  simp only [seq]
  constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith

lemma reprBox (s : Stable P) {f : Sp P → ℝ} (h : Profile (Sp P) f) :
    ∃ b : Box P, Fits b f := by
  induction h with
  | pt x => exact ⟨⟨seq x, seq x, x.property,x.property,le_rfl⟩,distTest x⟩
  | add n _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨_,fitsR s hb n⟩
  | join _ _ ih ik =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := ik
    refine ⟨⟨_,_,s.lo b.pl c.pl,s.hi b.pu c.pu,fun j =>
      le_trans (min_le_left _ _) ((b.lu j).trans (le_max_left _ _))⟩,?_⟩
    intro z r
    rw [max_le_iff, hb, hc, ← forall_and]
    apply forall_congr'
    intro j
    dsimp
    rw [show seq z j - min (b.l j) (c.l j) = max (seq z j - b.l j) (seq z j - c.l j) by rcases le_total (b.l j) (c.l j) with l|l; rw [min_eq_left l,max_eq_left (by linarith)]; rw [min_eq_right l,max_eq_right (by linarith)], show max (b.u j) (c.u j) - seq z j = max (b.u j - seq z j) (c.u j - seq z j) by rcases le_total (b.u j) (c.u j) with l|l; rw [max_eq_right l,max_eq_right (by linarith)]; rw [max_eq_left l,max_eq_left (by linarith)],max_le_iff,max_le_iff]
    tauto

lemma boxBody (s : Stable P) (b : Box P) : ∃ f : Body (Sp P), Fits b f.val := by
  obtain ⟨x,hx⟩ := make s b.pl
  obtain ⟨y,hy⟩ := make s b.pu
  refine ⟨⟨_,.join (.pt x) (.pt y)⟩,?_⟩
  intro z r
  change max (dist x z) (dist y z) ≤ r ↔ _
  rw [max_le_iff,distTest,distTest,hx,hy,← forall_and]
  apply forall_congr'
  intro j
  have q := b.lu j
  constructor
  · exact fun k => ⟨k.1.1,k.2.2⟩
  · rintro ⟨h,i⟩; constructor <;> constructor <;> linarith

lemma fits_le (s : Stable P) {b c : Box P} {f g : Sp P → ℝ}
    (h : Fits b f) (k : Fits c g) :
    f ≤ g ↔ c.l ≤ b.l ∧ b.u ≤ c.u := by
  constructor
  · intro le
    obtain ⟨x,hx⟩ := make s c.pl
    obtain ⟨y,hy⟩ := make s c.pu
    obtain ⟨m,hm⟩ := exists_nat_gt (dist x y)
    have md : (m:ℝ) ∈ D := by
      simpa [step] using D.nsmul_mem (stepD 0) m
    have gap := (distTest x y m).mp hm.le
    rw [hx,hy] at gap
    obtain ⟨z,hz⟩ := make s (s.move c.pl md)
    obtain ⟨w,hw⟩ := make s (s.move c.pu (D.neg_mem md))
    have aux (v : Sp P) (hv : g v ≤ m) :=
      (h v m).mp ((le v).trans hv)
    have az : g z ≤ m := by
      apply (k z m).mpr; rw [hz]; intro j
      have t := (gap j).1
      dsimp; constructor <;> linarith
    have aw : g w ≤ m := by
      apply (k w m).mpr; rw [hw]; intro j
      have t := (gap j).1
      dsimp; constructor <;> linarith
    constructor
    · intro j; have a := (aux z az j).1; rw [hz] at a; dsimp at a; linarith
    · intro j; have a := (aux w aw j).2; rw [hw] at a; dsimp at a; linarith
  · rintro ⟨l,u⟩ z
    apply (h z (g z)).mpr
    intro j
    obtain ⟨a,d⟩ := (k z (g z)).mp le_rfl j
    constructor <;> linarith [l j,u j]

lemma fits_eq (s : Stable P) {b : Box P} {f g : Body (Sp P)}
    (h : Fits b f.val) (k : Fits b g.val) : f = g :=
  le_antisymm ((fits_le s h k).mpr ⟨le_rfl,le_rfl⟩) ((fits_le s k h).mpr ⟨le_rfl,le_rfl⟩)

-- A coordinate order change that lands exactly on the target sequence class.
structure Change (P Q : Seq → Prop) (I : Set ℕ) where
  H : Seq → Seq
  ord : ∀ x y, H x ≤ H y ↔ x ≤ y
  into : ∀ x, P x → Q (H x)
  onto : ∀ y, Q y → ∃ x, P x ∧ H x = y
  up : ∀ n ∈ I, ∀ x, H (fun j => x j + step n) = (fun j => H x j + step n)
  dn : ∀ n ∈ I, ∀ x, H (fun j => x j + -step n) = (fun j => H x j + -step n)

variable {Q : Seq → Prop} {I : Set ℕ}
def Change.box (h : Change P Q I) (b : Box P) : Box Q :=
  ⟨h.H b.l,h.H b.u,h.into _ b.pl,h.into _ b.pu,(h.ord _ _).mpr b.lu⟩

theorem transfer (s : Stable P) (t : Stable Q) (h : Change P Q I) :
    Nonempty (Iso I (Sp P) (Sp Q)) := by
  let link (f : Body (Sp P)) (g : Body (Sp Q)) :=
    ∃ b, Fits b f.val ∧ Fits (h.box b) g.val
  have comp {f f' g g'} (a : link f g) (a' : link f' g') :
      g ≤ g' ↔ f ≤ f' := by
    obtain ⟨b,hb,kb⟩ := a
    obtain ⟨c,hc,kc⟩ := a'
    change g.val ≤ g'.val ↔ f.val ≤ f'.val
    rw [fits_le t kb kc, fits_le s hb hc]
    exact and_congr (h.ord _ _) (h.ord _ _)
  have ex (f : Body (Sp P)) : ∃ g, link f g := by
    obtain ⟨b,hb⟩ := reprBox s f.property
    obtain ⟨g,hg⟩ := boxBody t (h.box b)
    exact ⟨g,b,hb,hg⟩
  choose F hF using ex
  have unique {f g} (hg : link f g) : F f = g :=
    le_antisymm ((comp (hF f) hg).mpr le_rfl) ((comp hg (hF f)).mpr le_rfl)
  have bij : Function.Bijective F := by
    constructor
    · intro a b eq
      exact le_antisymm ((comp (hF a) (hF b)).mp eq.le)
        ((comp (hF b) (hF a)).mp eq.ge)
    · intro g
      obtain ⟨c,hc⟩ := reprBox t g.property
      obtain ⟨l,pl,el⟩ := h.onto _ c.pl
      obtain ⟨u,pu,eu⟩ := h.onto _ c.pu
      let b : Box P := ⟨l,u,pl,pu,(h.ord _ _).mp (by rw [el,eu]; exact c.lu)⟩
      obtain ⟨f,hf⟩ := boxBody s b
      refine ⟨f,unique ⟨b,hf,?_⟩⟩
      intro z r
      simpa only [Change.box,b,el,eu] using hc z r
  refine ⟨⟨⟨Equiv.ofBijective F bij,fun {a b} => comp (hF a) (hF b)⟩,?_⟩⟩
  intro n hn f
  change F (R n f) = R n (F f)
  obtain ⟨b,hb,kb⟩ := hF f
  have eq : h.box (b.expand s n) = (h.box b).expand t n := by
    simp only [Change.box,Box.expand,h.up n hn,h.dn n hn]
  apply unique
  refine ⟨b.expand s n,fitsR s hb n,?_⟩
  rw [eq]; exact fitsR t kb n
end Shift
end

/-! ## Ramp -/
open Filter Topology Set Shift
noncomputable section
namespace Shift
def speed (d : ℝ) (j : ℕ) := max 1 (((j:ℝ)+1)*d)
def bump (d : ℝ) (j : ℕ) (t : ℝ) :=
  d * (min 1 (speed d j * Int.fract (t/d)) - Int.fract (t/d))

variable {d : ℝ}
lemma bump_cont (d : ℝ) (j : ℕ) : Continuous (bump d j) := by
  let g (a : ℝ) := min 1 (speed d j * a) - a
  have hg : Continuous g := by unfold g; fun_prop
  have he : g 0 = g 1 := by
    have h : 1 ≤ speed d j := le_max_left _ _
    simp [g,min_eq_left h]
  exact continuous_const.mul ((hg.continuousOn.comp_fract'' he).comp (continuous_id.div_const d))

lemma bump_bound (hd : 0 < d) (j : ℕ) (t : ℝ) :
    0 ≤ bump d j t ∧ bump d j t ≤ d := by
  have a := Int.fract_nonneg (t/d)
  have b := Int.fract_lt_one (t/d)
  have c : 1 ≤ speed d j := le_max_left _ _
  unfold bump
  constructor
  · apply mul_nonneg hd.le
    apply sub_nonneg.mpr
    exact le_min b.le (le_mul_of_one_le_left a c)
  · apply mul_le_of_le_one_right hd.le
    exact le_trans (sub_le_self _ a) (min_le_left _ _)

lemma bump_period (hd : 0 < d) (j : ℕ) (t : ℝ) (m : ℤ) :
    bump d j (t + m*d) = bump d j t := by
  unfold bump
  rw [add_div,mul_div_cancel_right₀ _ hd.ne',Int.fract_add_intCast]

lemma bump_eq (hd : 0 < d) (j : ℕ) (t : ℝ) :
    t + bump d j t =
      d * ((⌊t/d⌋:ℝ) + min 1 (speed d j * Int.fract (t/d))) := by
  unfold bump
  have l : d * Int.fract (t/d) = t - d * (⌊t/d⌋:ℝ) := by
    rw [Int.fract,mul_sub,mul_div_cancel₀ _ hd.ne']
  linarith

lemma bump_mono (hd : 0 < d) (j : ℕ) {a b : ℝ} (h : a ≤ b) :
    a + bump d j a ≤ b + bump d j b := by
  rw [bump_eq hd,bump_eq hd]
  apply mul_le_mul_of_nonneg_left _ hd.le
  have l := div_le_div_of_nonneg_right h hd.le
  rcases (Int.floor_mono l).eq_or_lt with e|e
  · have p : Int.fract (a/d) ≤ Int.fract (b/d) := by
      simp only [Int.fract,e]; exact sub_le_sub_right l _
    rw [e]
    have s : 0 ≤ speed d j := le_trans zero_le_one (le_max_left _ _)
    gcongr
  · have k : (⌊a/d⌋:ℝ)+1 ≤ ⌊b/d⌋ := by exact_mod_cast (Int.add_one_le_of_lt e)
    have s : 0 ≤ speed d j := le_trans zero_le_one (le_max_left _ _)
    exact le_trans (add_le_add le_rfl (min_le_left _ _))
      (k.trans (le_add_of_nonneg_right (le_min zero_le_one (mul_nonneg s (Int.fract_nonneg _)))))

lemma fast {u : ℝ} (hu : 0 < u) :
    ∀ᶠ j : ℕ in atTop, 1 ≤ ((j:ℝ)+1)*u := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/u)
  filter_upwards [eventually_ge_atTop n] with j hj
  have hh : (n:ℝ) ≤ j := by exact_mod_cast hj
  exact (div_le_iff₀ hu).mp (by linarith)

lemma exceptional (hd : 0 < d) {x : Seq} {a : ℝ} (h : Tendsto x atTop (𝓝 a)) :
    ∀ᶠ j in atTop, bump d j (x j-a) = d * testSeq x a j - (x j-a) := by
  filter_upwards [fast (show 0 < d/2 by linarith),Metric.tendsto_nhds.mp h (d/2) (by linarith)] with j hj hr
  rw [Real.dist_eq,abs_lt] at hr
  have sp : 2 ≤ ((j:ℝ)+1)*d := by linarith
  have es : speed d j = ((j:ℝ)+1)*d := max_eq_right (by linarith)
  have e := bump_eq hd j (x j-a)
  rw [es] at e
  unfold testSeq clip
  by_cases hp : a ≤ x j
  · have ef : ⌊(x j-a)/d⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_zero,zero_add]
      exact ⟨div_nonneg (sub_nonneg.mpr hp) hd.le,(div_lt_iff₀ hd).mpr (by linarith)⟩
    rw [Int.fract,ef,Int.cast_zero,sub_zero,zero_add,mul_assoc,
      mul_div_cancel₀ _ hd.ne'] at e
    rw [max_eq_right (mul_nonneg (by positivity) (sub_nonneg.mpr hp))]
    linarith
  · have ef : ⌊(x j-a)/d⌋ = -1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨(le_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr (by linarith)⟩
    have ff : 1/2 ≤ Int.fract ((x j-a)/d) := by
      rw [Int.fract,ef]; push_cast
      have : -(1/2:ℝ) ≤ (x j-a)/d := (le_div_iff₀ hd).mpr (by linarith)
      linarith
    have m : 1 ≤ ((j:ℝ)+1)*d*Int.fract ((x j-a)/d) := by nlinarith
    rw [min_eq_left m, ef] at e
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)), min_eq_right zero_le_one]
    push_cast at e; linarith

lemma regular (hd : 0 < d) {x : Seq} {a : ℝ} (h : Tendsto x atTop (𝓝 a))
    (ne : ∀ m : ℤ, a ≠ m*d) : C (fun j => bump d j (x j)) := by
  let m := ⌊a/d⌋
  have al : (m:ℝ)*d < a := lt_of_le_of_ne ((le_div_iff₀ hd).mp (Int.floor_le _)) (Ne.symm (ne _))
  have ah : a < ((m:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  let u := (a-m*d)/2
  have pu : 0 < u := by unfold u; linarith
  refine ⟨d*(m+1)-a, (tendsto_const_nhds.sub h).congr' ?_⟩
  filter_upwards [fast pu,h.eventually_lt tendsto_const_nhds ah, tendsto_const_nhds.eventually_lt h (show m*d+u < a by unfold u; linarith)] with j hj hi lo
  have ef : ⌊x j/d⌋ = m := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr hi⟩
  have sp : ((j:ℝ)+1)*d ≤ speed d j := le_max_right _ _
  have k : 1 ≤ speed d j * Int.fract (x j/d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right sp (Int.fract_nonneg _))
    rw [Int.fract,ef,mul_assoc,mul_sub,mul_div_cancel₀ _ hd.ne']
    exact hj.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have e := bump_eq hd j (x j)
  rw [min_eq_left k,ef] at e
  linarith
end Shift
end

/-! ## Warp -/
noncomputable section
namespace Shift
open Filter Topology Set

abbrev Index (d : ℝ) := {q : ℝ // q ∈ D ∧ 0 ≤ q ∧ q < d}
variable {d : ℝ}
lemma indexCount (d : ℝ) : Countable (Index d) := by
  apply Set.countable_coe_iff.mpr
  refine (Set.countable_range (fun x : ℚ => (x:ℝ))).mono ?_
  rintro x ⟨hx,rest⟩; clear rest
  change ∃ r : ℚ, (r:ℝ) = x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n,rfl⟩ := hx
    exact ⟨(1/2:ℚ)^n,by simp [step]⟩
  | one => exact ⟨0,by simp⟩
  | mul x y _ _ a b =>
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,rfl⟩ := b
    exact ⟨i+j,by simp⟩
  | inv x _ a =>
    obtain ⟨i,rfl⟩ := a
    exact ⟨-i,by simp⟩

structure Mass (d : ℝ) where
  pos : 0 < d
  mem : d ∈ D
  w : Index d → ℝ
  wp : ∀ q, 0 < w q
  summ : Summable w
  total : ∑' q, w q = 1/2

lemma massExists (hd : 0 < d) (hD : d ∈ D) : Nonempty (Mass d) := by
  haveI := indexCount d
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat (Index d)
  let u (q : Index d) := (1/2:ℝ) ^ i q
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp_injective hi
  have up (q) : 0 < u q := by unfold u; positivity
  let S := ∑' q, u q
  have ps : 0 < S := hu.tsum_pos (fun q => (up q).le) ⟨0,D.zero_mem,le_rfl,hd⟩ (up _)
  refine ⟨⟨hd,hD,fun q => u q * (1/2/S),fun q => mul_pos (up q) (by positivity),
    hu.mul_right _,?_⟩⟩
  rw [hu.tsum_mul_right]
  exact mul_div_cancel₀ _ ps.ne'

lemma indexAt (hd : 0 < d) (hD : d ∈ D) {a : ℝ} (ha : a ∈ D) :
    ∃ q : Index d, ∃ m : ℤ, a-q.val = m*d := by
  let m := ⌊a/d⌋
  have hm : (m:ℝ)*d ∈ D := by simpa using D.zsmul_mem hD m
  have lo : (m:ℝ)*d ≤ a := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hi : a < ((m:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  exact ⟨⟨a-m*d,D.sub_mem ha hm,by linarith,by linarith⟩,m,by dsimp; ring⟩

lemma indexUnique (hd : 0 < d) {a : ℝ} {q r : Index d} {m n : ℤ}
    (e : a-q.val=m*d) (f : a-r.val=n*d) : q=r := by
  have k (p : Index d) (i : ℤ) (eq : a-p.val=i*d) : ⌊a/d⌋=i := by
    apply Int.floor_eq_iff.mpr
    exact ⟨(le_div_iff₀ hd).mpr (by linarith [p.property.2.1]),
      (div_lt_iff₀ hd).mpr (by linarith [p.property.2.2])⟩
  have : m=n := (k q m e).symm.trans (k r n f)
  subst n
  exact Subtype.ext (by linarith)

namespace Mass
variable (p : Mass d)
def part (j : ℕ) (t : ℝ) (q : Index d) := p.w q * bump d j (t-q.val)
def H (j : ℕ) (t : ℝ) := t + ∑' q, p.part j t q
def mapSeq (x : Seq) : Seq := fun j => p.H j (x j)

lemma bound (j : ℕ) (t : ℝ) (q : Index d) : ‖p.part j t q‖ ≤ p.w q * d := by
  obtain ⟨l,u⟩ := bump_bound p.pos j (t-q.val)
  unfold part; rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (p.wp q).le l)]
  exact mul_le_mul_of_nonneg_left u (p.wp q).le

lemma sum (j : ℕ) (t : ℝ) : Summable (p.part j t) :=
  .of_norm_bounded _ (p.summ.mul_right d) (p.bound j t)

lemma cont (j : ℕ) : Continuous (p.H j) := by
  have a : Continuous (fun t => ∑' q, p.part j t q) := by
    apply continuous_tsum (f:=fun q t => p.part j t q) _ (p.summ.mul_right d)
    · exact fun q t => p.bound j t q
    · intro q
      exact continuous_const.mul ((bump_cont d j).comp (continuous_id.sub continuous_const))
  exact continuous_id.add a

lemma rangeH (j : ℕ) (t : ℝ) : t ≤ p.H j t ∧ p.H j t ≤ t+d := by
  have b := (p.sum j t).tsum_le_tsum (fun q => (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using p.bound j t q)) (p.summ.mul_right d)
  rw [p.summ.tsum_mul_right,p.total] at b
  unfold H
  exact ⟨le_add_of_nonneg_right (tsum_nonneg fun q =>
    mul_nonneg (p.wp q).le (bump_bound p.pos j _).1), by linarith [p.pos]⟩

lemma ontoH (j : ℕ) (a : ℝ) : ∃ t, p.H j t = a := by
  obtain ⟨t,_,h⟩ := intermediate_value_Icc (show a-d ≤ a by linarith [p.pos])
    (p.cont j).continuousOn (show a ∈ Icc (p.H j (a-d)) (p.H j a) from
    ⟨by linarith [(p.rangeH j (a-d)).2], (p.rangeH j a).1⟩)
  exact ⟨t,h⟩

lemma slope (j : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (b-a)/2 ≤ p.H j b - p.H j a := by
  have k (q : Index d) : p.w q * (a-b) ≤ p.part j b q - p.part j a q := by
    unfold part; rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (p.wp q).le
    linarith [bump_mono p.pos j (sub_le_sub_right hab q.val)]
  have z := (p.summ.mul_right (a-b)).tsum_le_tsum k ((p.sum j b).sub (p.sum j a))
  rw [p.summ.tsum_mul_right,p.total,(p.sum j b).tsum_sub (p.sum j a)] at z
  unfold H; linarith

lemma mono (j : ℕ) : StrictMono (p.H j) := by
  intro a b h; linarith [p.slope j h.le]

lemma period (j : ℕ) (t : ℝ) (m : ℤ) :
    p.H j (t + m*d) = p.H j t + m*d := by
  unfold H; rw [add_right_comm t]
  apply congrArg (fun z => t + z + m*d)
  apply tsum_congr
  intro q
  unfold part
  rw [show t + m*d - q.val = (t-q.val) + m*d by ring,bump_period p.pos]
end Mass
end Shift
end

/-! ## Limits -/
noncomputable section
namespace Shift
open Filter Topology Set
namespace Mass
variable {d : ℝ} (p : Mass d) {x : Seq} {a : ℝ}

lemma seriesC (f : ℕ → Index d → ℝ) (h : ∀ q, C (fun j => f j q))
    (b : ∀ j q, ‖f j q‖ ≤ p.w q * d) :
    C (fun j => ∑' q, f j q) := by
  unfold C at h
  choose g hg using h
  exact ⟨_,tendsto_tsum_of_dominated_convergence (f:=f) (p.summ.mul_right d)
    hg (Eventually.of_forall b)⟩

lemma normal (hx : Tendsto x atTop (𝓝 a)) (q : Index d)
    (no : ∀ m : ℤ, a-q.val ≠ m*d) :
    C (fun j => p.part j (x j) q) := by
  obtain ⟨b,hb⟩ := regular p.pos (hx.sub (tendsto_const_nhds (x:=q.val))) no
  exact ⟨p.w q*b,tendsto_const_nhds.mul hb⟩

lemma exact_term (hx : Tendsto x atTop (𝓝 a)) (q : Index d)
    (m : ℤ) (e : a-q.val = m*d) :
    (fun j => p.part j (x j) q) =ᶠ[atTop]
      (fun j => p.w q * (d * testSeq x a j - (x j-a))) := by
  filter_upwards [exceptional p.pos hx] with j hj
  unfold part
  rw [show x j - q.val = x j - a + m*d by linarith, bump_period p.pos, hj]

lemma into (hx : Y x) : C (p.mapSeq x) := by
  obtain ⟨a,ha,t⟩ := hx
  have parts (q : Index d) : C (fun j => p.part j (x j) q) := by
    by_cases h : ∃ m : ℤ, a-q.val = m*d
    · obtain ⟨m,e⟩ := h
      have ad : a ∈ D := by
        have l : (m:ℝ)*d ∈ D := by simpa using D.zsmul_mem p.mem m
        rw [show a=m*d+q.val by linarith]; exact D.add_mem l q.property.1
      obtain ⟨b,hb⟩ := t ad
      refine ⟨p.w q * (d*b-(a-a)), ?_⟩
      apply Tendsto.congr' (p.exact_term ha q m e).symm
      exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hb).sub (ha.sub tendsto_const_nhds))
    · exact p.normal ha q (not_exists.mp h)
  obtain ⟨b,hb⟩ := p.seriesC (fun j => p.part j (x j)) parts (fun j => p.bound j (x j))
  exact ⟨a+b,ha.add hb⟩

lemma reflects (hx : Tendsto x atTop (𝓝 a)) (hy : C (p.mapSeq x)) : Y x := by
  classical
  refine ⟨a,hx,fun ad => ?_⟩
  obtain ⟨q,m,e⟩ := indexAt p.pos p.mem ad
  let f (j : ℕ) (r : Index d) := if r = q then (0:ℝ) else p.part j (x j) r
  have parts (r : Index d) : C (fun j => f j r) := by
    by_cases hr : r=q
    · simp only [f,if_pos hr]
      exact ⟨0,tendsto_const_nhds⟩
    · simp only [f,if_neg hr]
      exact p.normal hx r (fun n hn => hr (indexUnique p.pos hn e))
  have bd (j) (r : Index d) : ‖f j r‖ ≤ p.w r * d := by
    dsimp [f]
    split
    · rw [abs_zero]; exact mul_nonneg (p.wp r).le p.pos.le
    · exact p.bound j _ r
  obtain ⟨l,hl⟩ := p.seriesC f parts bd
  obtain ⟨v,hv⟩ := hy
  have hterm : Tendsto (fun j => p.part j (x j) q) atTop (𝓝 (v-a-l)) := by
    apply ((hv.sub hx).sub hl).congr'
    filter_upwards with j
    simp only [mapSeq,H,(p.sum j (x j)).tsum_eq_add_tsum_ite q, f]
    ring
  have h := hterm.congr' (p.exact_term hx q m e)
  refine ⟨_,(((h.div_const (p.w q)).add (hx.sub (tendsto_const_nhds (x:=a)))).div_const d).congr' ?_⟩
  filter_upwards with j
  rw [mul_div_cancel_left₀ _ (p.wp q).ne',sub_add_cancel,mul_div_cancel_left₀ _ p.pos.ne']

lemma constLimit (t : ℝ) : C (fun j => p.H j t) :=
  p.into (eventualY (a:=t) (Eventually.of_forall fun _ => rfl))

lemma preconv (hy : C (p.mapSeq x)) : C x := by
  obtain ⟨b,hb⟩ := hy
  obtain ⟨M,_,hM⟩ := (Metric.isBounded_range_of_tendsto _ hb).exists_pos_norm_le
  have bnd (j : ℕ) : x j ∈ Icc (-M-d) M := by
    have k : |p.H j (x j)| ≤ M := hM _ ⟨j,rfl⟩
    rw [abs_le] at k
    constructor <;> linarith [(p.rangeH j (x j)).1,(p.rangeH j (x j)).2]
  obtain ⟨a,_,φ,hφ,hsub⟩ := isCompact_Icc.tendsto_subseq bnd
  have hv := hb.comp hφ.tendsto_atTop
  refine ⟨a,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro t ht
    obtain ⟨l,hl⟩ := p.constLimit t
    have q : (a-t)/2 ≤ b-l := by
      apply le_of_tendsto_of_tendsto ((hsub.sub tendsto_const_nhds).div_const 2)
        (hv.sub (hl.comp hφ.tendsto_atTop))
      filter_upwards [tendsto_const_nhds.eventually_lt hsub ht] with i hi
      exact p.slope (φ i) hi.le
    filter_upwards [hl.eventually_lt hb (by linarith)] with j hj
    exact (p.mono j).lt_iff_lt.mp hj
  · intro t ht
    obtain ⟨l,hl⟩ := p.constLimit t
    have q : (t-a)/2 ≤ l-b := by
      apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hsub).div_const 2)
        ((hl.comp hφ.tendsto_atTop).sub hv)
      filter_upwards [hsub.eventually_lt tendsto_const_nhds ht] with i hi
      exact p.slope (φ i) hi.le
    filter_upwards [hb.eventually_lt hl (by linarith)] with j hj
    exact (p.mono j).lt_iff_lt.mp hj

lemma ontoSeq (y : Seq) (hy : C y) : ∃ x, Y x ∧ p.mapSeq x = y := by
  choose x hx using fun j => p.ontoH j (y j)
  have e : p.mapSeq x = y := funext hx
  have h : C (p.mapSeq x) := e.symm ▸ hy
  obtain ⟨a,ha⟩ := p.preconv h
  exact ⟨x,p.reflects ha h,e⟩
end Mass
end Shift
end

/-! ## Threshold -/
noncomputable section
namespace Shift
open Filter Topology

lemma multiple {n N : ℕ} (h : n ≤ N) : ∃ m : ℤ, step n = m * step N := by
  refine ⟨(2:ℤ)^(N-n),?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  unfold step
  push_cast
  rw [pow_add,mul_left_comm,← mul_pow]
  norm_num

theorem finiteIso {I : Set ℕ} (hi : I.Finite) : Nonempty (Iso I (Sp Y) (Sp C)) := by
  obtain ⟨N,hN⟩ := hi.bddAbove
  obtain ⟨p⟩ := massExists (spos N) (stepD N)
  refine transfer stableY stableC ⟨p.mapSeq,?_,fun _ => p.into, p.ontoSeq,?_,?_⟩
  · intro x y
    exact ⟨fun a j => (p.mono j).le_iff_le.mp (a j),
      fun a j => (p.mono j).monotone (a j)⟩
  · intro n hn x
    obtain ⟨m,e⟩ := multiple (hN hn)
    funext j
    simp only [Mass.mapSeq,e,p.period]
  · intro n hn x
    obtain ⟨m,e⟩ := multiple (hN hn)
    funext j
    simpa only [Int.cast_neg,neg_mul,e] using p.period j (x j) (-m)

instance hasY : Nonempty (Sp Y) := by
  obtain ⟨b,_⟩ := make stableY (x:=fun _ => 0) (eventualY (a:=0) (Eventually.of_forall fun _ => rfl))
  exact ⟨b⟩
instance hasC : Nonempty (Sp C) := by
  obtain ⟨b,_⟩ := make stableC (x:=fun _ => 0) ⟨0,tendsto_const_nhds⟩
  exact ⟨b⟩

def Rigid (I : Set ℕ) : Prop :=
  ∀ (X Z : Type) [MetricSpace X] [MetricSpace Z] [Nonempty X] [Nonempty Z]
    (f : Iso I X Z), Isometry (pts f.e)

def Detects (I : Set ℕ) : Prop :=
  ∀ (X Z : Type) [MetricSpace X] [MetricSpace Z] [Nonempty X] [Nonempty Z],
    Iso I X Z → (CompleteSpace X ↔ CompleteSpace Z)

theorem rigid_detects {I : Set ℕ} (h : Rigid I) : Detects I := by
  intro X Z _ _ _ _ f
  exact (IsometryEquiv.mk (pts f.e) (h X Z f)).completeSpace_iff

theorem same_pair :
    CompleteSpace (Sp C) ∧ ¬ CompleteSpace (Sp Y) ∧
    closure {x : B | Y x} = {x : B | C x} ∧
    ∀ I : Set ℕ, I.Finite → Nonempty (Iso I (Sp Y) (Sp C)) :=
  ⟨Ccomplete,Yincomplete,Ydense,fun _ => finiteIso⟩

/-- Theorem 5.1, all three implications in cyclic order. -/
theorem threshold (I : Set ℕ) :
    (I.Infinite → Rigid I) ∧ (Rigid I → Detects I) ∧ (Detects I → I.Infinite) := by
  refine ⟨fun hi _ _ _ _ _ _ f => positive hi f, rigid_detects, ?_⟩
  intro hd hf
  obtain ⟨f⟩ := finiteIso hf
  exact Yincomplete ((hd _ _ f).mpr Ccomplete)

theorem sharp (I : Set ℕ) : Detects I ↔ I.Infinite :=
  ⟨(threshold I).2.2,fun h => (threshold I).2.1 ((threshold I).1 h)⟩

theorem rigid_iff (I : Set ℕ) : Rigid I ↔ I.Infinite :=
  ⟨fun h => (sharp I).mp (rigid_detects h), (threshold I).1⟩
end Shift

#print axioms Shift.same_pair
#print axioms Shift.threshold
#print axioms Shift.sharp
#print axioms Shift.rigid_iff
end

/-! ## Correspondence -/
noncomputable section
namespace Shift
open Filter Topology
variable {X Z : Type} [MetricSpace X] [MetricSpace Z]

/-- Finite nonempty binary maxima with shifts only at leaves. -/
inductive Flat (X : Type) [MetricSpace X] : (X → ℝ) → Prop
| leaf (x : X) (k n : ℕ) : Flat X (fun z => dist x z + k * step n)
| join {f g} : Flat X f → Flat X g → Flat X (fun z => max (f z) (g z))

lemma dyadicSum (k n m : ℕ) : ∃ a b : ℕ,
    k * step n + step m = a * step b := by
  refine ⟨k*2^m+2^n,n+m,?_⟩
  have inv (p : ℕ) : (2:ℝ)^p * step p = 1 := by
    unfold step; rw [← mul_pow]; norm_num
  rw [show step (n+m) = step n * step m by unfold step; rw [pow_add]]
  push_cast
  calc
    _ = k * step n * (2^m * step m) + step m * (2^n * step n) := by rw [inv,inv]; ring
    _ = _ := by ring

theorem flat_iff {f : X → ℝ} : Flat X f ↔ Profile X f := by
  constructor
  · intro h
    induction h with
    | leaf x k n =>
      have eq : (fun z => dist x z + k * step n) = ((R n)^[k] (point x)).val :=
        funext fun z => (it_val n k (point x) z).symm
      rw [eq]; exact Subtype.property _
    | join _ _ a b => exact .join a b
  · intro h
    have move {g : X → ℝ} (hg : Flat X g) (m : ℕ) :
        Flat X (fun z => g z + step m) := by
      induction hg with
      | leaf x k n =>
        obtain ⟨a,b,he⟩ := dyadicSum k n m
        simp only [add_assoc,he]; exact .leaf _ _ _
      | join p q a b =>
        simp only [max_add_add_right]
        convert Flat.join a b using 1
        funext z
        exact (max_add_add_right _ _ _).symm
    induction h with
    | pt x => simpa using Flat.leaf x 0 0
    | add n _ a => exact move a n
    | join _ _ a b => exact .join a b

def meet (a b : Body X) : Body X := ⟨_,.join a.property b.property⟩
theorem epi_meet (a b : Body X) : epi (meet a b) = epi a ∩ epi b := by
  ext z; exact (max_le_iff (a:=a.val z.1) (b:=b.val z.1) (c:=z.2))

theorem epi_shift (a : Body X) (n : ℕ) (x : X) (t : ℝ) :
    (x,t) ∈ epi (R n a) ↔ (x,t-step n) ∈ epi a := by
  exact (le_sub_iff_add_le (a:=a.val x) (b:=step n) (c:=t)).symm

theorem iso_meet {I : Set ℕ} (F : Iso I X Z) (a b : Body X) :
    F.e (meet a b) = meet (F.e a) (F.e b) := by
  have least {W : Type} [MetricSpace W] (x y z : Body W) :
      meet x y ≤ z ↔ x ≤ z ∧ y ≤ z :=
    ⟨fun k => ⟨fun i => (max_le_iff.mp (k i)).1,fun i => (max_le_iff.mp (k i)).2⟩,
      fun k i => max_le (k.1 i) (k.2 i)⟩
  apply le_antisymm
  · rw [← F.e.le_symm_apply,least, F.e.le_symm_apply, F.e.le_symm_apply]
    exact (least _ _ _).mp le_rfl
  · rw [least,F.e.le_iff_le,F.e.le_iff_le]; exact (least _ _ _).mp le_rfl

def ratTail (n : ℕ) (r : Fin n → ℚ) (t : ℚ) : Seq :=
  fun j => if h : j<n then r ⟨j,h⟩ else (t:ℝ)

lemma ratC (n : ℕ) (r : Fin n → ℚ) (t : ℚ) : C (ratTail n r t) := by
  apply stableC.constTail (a:=(t:ℝ))
  filter_upwards [eventually_ge_atTop n] with j hj
  simp [ratTail,not_lt.mpr hj]

def code (n : ℕ) (r : Fin n → ℚ) (t : ℚ) : B := (bounded (ratC n r t)).choose

theorem sepC : TopologicalSpace.IsSeparable {x : B | C x} := by
  have count : (⋃ n, ⋃ r, Set.range (code n r)).Countable :=
    Set.countable_iUnion (fun n => Set.countable_iUnion fun r => Set.countable_range _)
  apply count.isSeparable.closure.mono
  rintro x ⟨a,ha⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have h : 0 < ε/3 := by linarith
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp ha _ h
  obtain ⟨t,ht⟩ := exists_rat_near a h
  choose r hr using fun j : Fin n => exists_rat_near (x j) h
  refine ⟨code n r t, Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨r,⟨t,rfl⟩⟩⟩,
    lt_of_le_of_lt ?_ (show 2*(ε/3)<ε by linarith)⟩
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro j
  have e : (code n r t : Seq) = ratTail n r t := (bounded (ratC n r t)).choose_spec
  rw [congrFun e j]
  unfold ratTail
  split
  next hj =>
    rw [Real.dist_eq]
    exact (hr ⟨j,hj⟩).le.trans (by linarith)
  next hj =>
    have l : dist a (t:ℝ) < ε/3 := by rwa [Real.dist_eq]
    linarith [dist_triangle (x j) a (t:ℝ), hn j (by omega)]

theorem separable_pair :
    TopologicalSpace.SeparableSpace (Sp C) ∧ TopologicalSpace.SeparableSpace (Sp Y) :=
  ⟨sepC.separableSpace,(sepC.mono (u:={x : B | Y x}) (fun _ h => YC h)).separableSpace⟩
end Shift
#print axioms Shift.flat_iff
#print axioms Shift.iso_meet
#print axioms Shift.epi_meet
#print axioms Shift.epi_shift
#print axioms Shift.reverse_epi
#print axioms Shift.separable_pair
end

/-! ## Directed -/
noncomputable section
namespace Shift
open Filter Topology
variable {X : Type} [MetricSpace X]
structure Probe (X : Type) where
  x : X
  k : ℕ
  n : ℕ

namespace Probe
def r (p : Probe X) : ℝ := p.k * step p.n
def body (p : Probe X) := (R p.n)^[p.k] (point p.x)
omit [MetricSpace X] in lemma nn (p : Probe X) : 0 ≤ p.r := mul_nonneg (by positivity) (spos _).le
lemma val (p : Probe X) (z : X) : p.body.val z = dist p.x z + p.r :=
  it_val p.n p.k (point p.x) z

lemma incl (p q : Probe X) :
    epi p.body ⊆ epi q.body ↔ dist p.x q.x + q.r ≤ p.r := by
  rw [reverse_epi]
  constructor
  · intro h
    have a : q.body.val p.x ≤ p.body.val p.x := h p.x
    rwa [val,val,dist_self,zero_add,dist_comm] at a
  · intro h z
    change q.body.val z ≤ p.body.val z
    rw [val,val]
    linarith [dist_triangle q.x p.x z,dist_comm q.x p.x]

lemma above (p : Probe X) (x : X) : epi p.body ⊆ epi (point x) ↔ dist p.x x ≤ p.r := by
  simpa [body,r] using p.incl (⟨x,0,0⟩ : Probe X)

def Dir (s : Set (Probe X)) := ∀ p ∈ s, ∀ q ∈ s,
  ∃ t ∈ s, epi p.body ⊆ epi t.body ∧ epi q.body ⊆ epi t.body
def Fine (s : Set (Probe X)) := ∀ ε : ℝ, 0 < ε → ∃ p ∈ s, p.r < ε
def Upper (s : Set (Probe X)) (x : X) := ∀ p ∈ s, epi p.body ⊆ epi (point x)

theorem unique {s : Set (Probe X)} (hf : Fine s) {x y : X}
    (hx : Upper s x) (hy : Upper s y) : x = y := by
  by_contra h
  have a := dist_pos.mpr h
  obtain ⟨p,hp,e⟩ := hf (dist x y/2) (by linarith)
  linarith [dist_triangle x p.x y,dist_comm x p.x,(p.above x).mp (hx p hp),
    (p.above y).mp (hy p hp)]

theorem all_upper [CompleteSpace X] {s : Set (Probe X)} (hs : s.Nonempty)
    (hd : Dir s) : ∃ x, Upper s x := by
  let a := sInf (r '' s)
  have lo : BddBelow (r '' s) := ⟨0,by rintro _ ⟨q,_,rfl⟩; exact q.nn⟩
  have low (p : Probe X) (h : p ∈ s) : a ≤ p.r := csInf_le lo ⟨p,h,rfl⟩
  have gap (p q : Probe X) (hp : p ∈ s) (hq : q ∈ s) :
      dist p.x q.x ≤ p.r+q.r-2*a := by
    obtain ⟨t,ht,h,k⟩ := hd p hp q hq
    linarith [dist_triangle p.x t.x q.x,dist_comm t.x q.x,low t ht,
      (p.incl t).mp h,(q.incl t).mp k]
  have ex (n : ℕ) : ∃ p ∈ s, p.r < a + step n := by
    obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := exists_lt_of_csInf_lt (hs.image r)
      (show a < a + step n from lt_add_of_pos_right a (spos n))
    exact ⟨p,hp,h⟩
  choose p hp h using ex
  have lt : Tendsto step atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have cc : CauchySeq (fun n => (p n).x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lt.eventually (gt_mem_nhds (show 0<ε/2 by linarith)))
    refine ⟨N,fun i hi j hj => ?_⟩
    linarith [h i,h j,gap _ _ (hp i) (hp j),hN i hi,hN j hj]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cc
  refine ⟨x,fun q hq => (q.above x).mpr ?_⟩
  have pa : 0 ≤ a := le_csInf (hs.image r) (by rintro _ ⟨u,_,rfl⟩; exact u.nn)
  have lim : Tendsto (fun i => q.r + step i) atTop (𝓝 q.r) :=
    by simpa using (tendsto_const_nhds (x:=q.r)).add lt
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=q.x)).dist hx) lim
  filter_upwards with i
  linarith [gap _ _ hq (hp i),h i]

theorem of_fine (h : ∀ s : Set (Probe X), s.Nonempty → Dir s → Fine s → ∃ x, Upper s x) :
    CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let s : Set (Probe X) := {p | ∃ i n : ℕ, p = ⟨u i,1,n⟩ ∧
    ∀ j ≥ i, dist (u i) (u j) < step n/2}
  have sel (n m : ℕ) : ∃ i ≥ m, (⟨u i,1,n⟩ : Probe X) ∈ s := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (step n/2) (half_pos (spos n))
    exact ⟨max m N,le_max_left _ _,_,n,rfl,
      fun j hj => hN _ (le_max_right _ _) _ ((le_max_right _ _).trans hj)⟩
  have fine : Fine s := by
    intro ε he
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show (1/2:ℝ)<1 by norm_num)
    obtain ⟨i,_,hi⟩ := sel n 0
    exact ⟨_,hi,by simpa [r,step] using hn⟩
  obtain ⟨p,hp,_⟩ := fine 1 one_pos
  have dir : Dir s := by
    rintro _ ⟨i,n,rfl,a⟩ _ ⟨j,m,rfl,b⟩
    let k := max n m + 1
    obtain ⟨l,hl,t⟩ := sel k (max i j)
    have small (v : ℕ) (h : v ≤ max n m) : step k ≤ step v / 2 := by
      unfold k step
      rw [pow_succ,mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h) (by norm_num)
    refine ⟨_,t,?_,?_⟩ <;> rw [incl] <;> simp only [r,Nat.cast_one,one_mul]
    · linarith [small n (le_max_left _ _),a l (by omega)]
    · linarith [small m (le_max_right _ _),b l (by omega)]
  obtain ⟨x,hx⟩ := h s ⟨p,hp⟩ dir fine
  refine ⟨x,Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  obtain ⟨q,hq,hr⟩ := fine (ε/2) (half_pos he)
  have d := (q.above x).mp (hx q hq)
  obtain ⟨i,n,rfl,t⟩ := hq
  simp only [r,Nat.cast_one,one_mul] at hr d
  exact ⟨i,fun j hj => by linarith [dist_triangle (u j) (u i) x,dist_comm (u j) (u i),t j hj]⟩

theorem completeness (X : Type) [MetricSpace X] :
    (CompleteSpace X ↔ ∀ s : Set (Probe X), s.Nonempty → Dir s → ∃ x, Upper s x) ∧
    (CompleteSpace X ↔ ∀ s : Set (Probe X), s.Nonempty → Dir s → Fine s → ∃ x, Upper s x) :=
  ⟨⟨fun _ _ a b => all_upper a b,fun h => of_fine fun s a b _ => h s a b⟩,
   ⟨fun _ _ a b _ => all_upper a b,of_fine⟩⟩
end Probe
end Shift
#print axioms Shift.Probe.completeness
#print axioms Shift.Probe.unique
end

/-! ## Logic -/
/- A direct deep embedding of the one-sorted finitary language of Corollary 5.5.
   Variables are named by natural numbers. Quantifiers rebind a single variable.
   Negation and the remaining connectives are definable from falsity and implication.
   Universal validity under assignments also handles open formulas. -/
noncomputable section
namespace Shift
variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {I : Set ℕ}

theorem maximal_iff (b : Body X) :
    (∀ c, epi b ⊆ epi c → epi c ⊆ epi b) ↔ ∃ x, b = point x := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := dominates b
    exact ⟨x, le_antisymm (reverse_epi.mp (h _ (reverse_epi.mpr hx))) hx⟩
  · rintro ⟨x,rfl⟩ c hc
    exact reverse_epi.mpr (minimal x c (reverse_epi.mp hc))

inductive Term
| var : ℕ → Term
| cap : Term → Term → Term
| shift : ℕ → Term → Term

inductive Formula
| bot : Formula
| equal : Term → Term → Formula
| incl : Term → Term → Formula
| imp : Formula → Formula → Formula
| all : ℕ → Formula → Formula

def Term.symbols : Term → Finset ℕ
| .var _ => ∅
| .cap s t => s.symbols ∪ t.symbols
| .shift n s => insert n s.symbols

def Formula.symbols : Formula → Finset ℕ
| .bot => ∅
| .equal s t | .incl s t => s.symbols ∪ t.symbols
| .imp p q => p.symbols ∪ q.symbols
| .all _ p => p.symbols

def Term.eval (v : ℕ → Body X) : Term → Body X
| .var n => v n
| .cap s t => meet (s.eval v) (t.eval v)
| .shift n s => R n (s.eval v)

def Formula.sat (v : ℕ → Body X) : Formula → Prop
| .bot => False
| .equal s t => s.eval v = t.eval v
| .incl s t => epi (s.eval v) ⊆ epi (t.eval v)
| .imp p q => p.sat v → q.sat v
| .all n p => ∀ b : Body X, p.sat (Function.update v n b)

lemma term_transfer (f : Iso I X Z) (v : ℕ → Body X) (t : Term)
    (h : ∀ n ∈ t.symbols, n ∈ I) :
    f.e (t.eval v) = t.eval (f.e ∘ v) := by
  induction t with
  | var n => rfl
  | cap a b i k =>
    simp only [Term.eval,iso_meet,i (fun n hn => h n (Finset.mem_union_left _ hn)),
      k (fun n hn => h n (Finset.mem_union_right _ hn))]
  | shift n a i =>
    simp only [Term.eval,f.comm n (h n (Finset.mem_insert_self _ _)),
      i (fun m hm => h m (Finset.mem_insert_of_mem hm))]

theorem formula_transfer (f : Iso I X Z) (v : ℕ → Body X) (t : Formula)
    (h : ∀ n ∈ t.symbols, n ∈ I) :
    t.sat v ↔ t.sat (f.e ∘ v) := by
  induction t generalizing v with
  | bot => rfl
  | equal a b =>
    simp only [Formula.sat,← term_transfer f v a (fun n hn => h n (Finset.mem_union_left _ hn)),
      ← term_transfer f v b (fun n hn => h n (Finset.mem_union_right _ hn)),f.e.injective.eq_iff]
  | incl a b =>
    simp only [Formula.sat,reverse_epi,← term_transfer f v a (fun n hn => h n (Finset.mem_union_left _ hn)),
      ← term_transfer f v b (fun n hn => h n (Finset.mem_union_right _ hn)),f.e.le_iff_le]
  | imp a b i k =>
    exact imp_congr (i v (fun n hn => h n (Finset.mem_union_left _ hn)))
      (k v (fun n hn => h n (Finset.mem_union_right _ hn)))
  | all n a i =>
    have eq (b : Body X) : f.e ∘ Function.update v n b =
        Function.update (f.e ∘ v) n (f.e b) := by
      funext j; by_cases e : j=n
      · subst j; simp
      · simp [e]
    simp only [Formula.sat]
    constructor
    · intro g c
      obtain ⟨b,rfl⟩ := f.e.surjective c
      rw [← eq]
      exact (i _ h).mp (g b)
    · intro g b
      apply (i _ h).mpr
      rw [eq]; exact g _

def Valid (X : Type) [MetricSpace X] (t : Formula) :=
  ∀ v : ℕ → Body X, t.sat v

theorem elementary (t : Formula) : Valid (Sp Y) t ↔ Valid (Sp C) t := by
  obtain ⟨f⟩ := finiteIso t.symbols.finite_toSet
  constructor
  · intro g v
    have h := (formula_transfer f (f.e.symm ∘ v) t (fun _ a => a)).mp (g _)
    have e : f.e ∘ (f.e.symm ∘ v) = v := by funext i; simp
    rwa [e] at h
  · exact fun g v => (formula_transfer f v t (fun _ a => a)).mpr (g _)

theorem no_theory : ¬ ∃ T : Set Formula,
    ∀ (W : Type) [MetricSpace W] [Nonempty W],
      CompleteSpace W ↔ ∀ t ∈ T, Valid W t := by
  rintro ⟨T,h⟩
  exact Yincomplete ((h (Sp Y)).mpr fun t ht =>
    (elementary t).mpr ((h (Sp C)).mp Ccomplete t ht))
end Shift
#print axioms Shift.maximal_iff
#print axioms Shift.elementary
#print axioms Shift.no_theory
end

namespace Shift
theorem proper_pair : {x : B | Y x} ⊂ {x : B | C x} := by
  refine ⟨fun _ h => YC h, ?_⟩
  intro h
  obtain ⟨b,hb⟩ := bounded (x:=missing) ⟨0,missing_lim⟩
  have t : Y (b : Seq) := h (show b ∈ {x : B | C x} from ⟨0,by rw [hb]; exact missing_lim⟩)
  rw [hb] at t
  exact missingY t
end Shift
#print axioms Shift.proper_pair
