import GG39bFiniteOrbitPartition
import P037DiffeomorphicNativeAtlas
import I13OriginalGlobalTransport

/-! Construct a genuine smooth positive weight from an ACTUAL cap interior
and its ACTUAL signed tail posting. A smooth finite partition supplies a
clock which is exactly the original outward clock wherever the interior
posting is absent. Averaging uses the original finite positive generator,
so the original outward clock is unchanged and signed invariance is proved.
No weight, tail law, or invariance conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
open Set Function Topology Filter Manifold
open scoped ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualPostedWeight
open GG39bSquareCover GG39bFiniteOrbit NativePositiveWeights P037NativeAtlas
#print NativePositiveWeights.BaseWeight

universe u v w a b
variable {EM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type v} [TopologicalSpace HM]
  {EY : Type w} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type a} [TopologicalSpace HY]
  {M : Type b} [TopologicalSpace M] [ChartedSpace HM M]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ EY HY)
  [FiniteDimensional ℝ EM] [IsManifold I ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (U : TopologicalSpace.Opens ℝ)
  (f : PartialDiffeomorph (J.prod 𝓘(ℝ)) I (Y × U) M ∞)
  (hfull : f.source = univ)
  (cap : Set M) (hcapOpen : IsOpen cap) (hcover : cap ∪ f.target = univ)

private def cover : Bool → Set M
  | false => cap
  | true => f.target

private def partition : Data I M Bool univ (cover I J U f cap) :=
  Classical.choice (exists_data isClosed_univ (cover I J U f cap)
    (by intro b;cases b;exact hcapOpen;exact f.open_target)
    (by intro p _;have hp : p∈cap ∪ f.target := hcover ▸ mem_univ p
        rcases hp with hp | hp
        · exact mem_iUnion.mpr ⟨false,hp⟩
        · exact mem_iUnion.mpr ⟨true,hp⟩))

local notation "P" => partition I J U f cap hcapOpen hcover

/-- A globally smooth extension of the literal signed posting clock. -/
def rawClock (p : M) : ℝ := ((P).scalar true p)^2 * (f.symm p).2.val

theorem rawClock_smooth : ContMDiff I 𝓘(ℝ) ∞ (rawClock I J U f cap hcapOpen hcover) := by
  apply contMDiff_of_tsupport
  intro p hp
  have hs : tsupport (rawClock I J U f cap hcapOpen hcover) ⊆ tsupport ((P).scalar true) := by
    apply closure_mono
    intro y hy
    by_contra hz
    exact hy (by simp [rawClock,notMem_support.mp hz])
  have hpf : p∈f.target := (P).support_subordinate true (hs hp)
  have hi := f.symm.contMDiffOn_toFun.contMDiffAt (f.open_target.mem_nhds hpf)
  have hc : ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : Y × U => q.2.val) :=
    contMDiff_subtype_val.comp contMDiff_snd
  exact (((P).smooth true p).pow 2).mul ((hc (f.symm p)).comp p hi)

include hfull in
theorem rawClock_posted (q : Y × U) (hq : f q ∉ cap) :
    rawClock I J U f cap hcapOpen hcover (f q) = q.2.val := by
  have hz : (P).scalar false (f q)=0 := by
    by_contra hn
    exact hq ((P).support_subordinate false (subset_closure hn))
  have hp := (P).square_sum (f q) (mem_univ _)
  simp only [Fintype.sum_bool,hz] at hp
  have hp1 : ((P).scalar true (f q))^2=1 := by nlinarith [hp]
  change ((P).scalar true (f q))^2 * (f.symm (f q)).2.val = _
  rw [hp1,one_mul]
  have hi : f.symm (f q) = q := f.left_inv (hfull ▸ mem_univ q)
  exact congrArg (fun r : Y × U => r.2.val) hi

theorem rawClock_lower (lower : ℝ) (hlower : lower≤0)
    (hU : ∀ t : U, lower≤t.val) (p : M) :
    lower≤rawClock I J U f cap hcapOpen hcover p := by
  have hsq : ((P).scalar true p)^2≤1 := by
    have hp := (P).square_sum p (mem_univ p)
    simp only [Fintype.sum_bool] at hp
    nlinarith [sq_nonneg ((P).scalar false p)]
  change lower≤((P).scalar true p)^2 * (f.symm p).2.val
  calc
    lower = 1*lower := (one_mul lower).symm
    _ ≤ ((P).scalar true p)^2*lower := mul_le_mul_of_nonpos_right hsq hlower
    _ ≤ ((P).scalar true p)^2*(f.symm p).2.val :=
      mul_le_mul_of_nonneg_left (hU _) (sq_nonneg _)

variable (T : M → M) (hT : ContMDiff I I ∞ T) (n : ℕ) (hn : 0<n)
  (period : ∀ p, T^[n] p=p)

/-- The original positive-generator orbit average, with the exact degree. -/
def clock (p : M) : ℝ := (n:ℝ)⁻¹ * GG39bFiniteOrbit.orbitSum T n (rawClock I J U f cap hcapOpen hcover) p

include hT in
theorem clock_smooth : ContMDiff I 𝓘(ℝ) ∞ (clock I J U f cap hcapOpen hcover T n) :=
  contMDiff_const.mul (orbitSum_smooth T hT n _ (rawClock_smooth I J U f cap hcapOpen hcover))

include period in
theorem clock_invariant (p : M) :
    clock I J U f cap hcapOpen hcover T n (T p) = clock I J U f cap hcapOpen hcover T n p := by
  exact congrArg (fun r : ℝ => (n:ℝ)⁻¹*r) (orbitSum_invariant T n period _ p)

include period in
theorem clock_iterate (k : ℕ) (p : M) :
    clock I J U f cap hcapOpen hcover T n (T^[k] p) = clock I J U f cap hcapOpen hcover T n p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',clock_invariant I J U f cap hcapOpen hcover T n period,ih]

variable (tau : Y × U → Y × U)
  (hpost : ∀ q, T (f q)=f (tau q))
  (htime : ∀ q, (tau q).2=q.2)
  (hout : ∀ q : Y × U, 0≤q.2.val → f q∉cap)

include hfull hn hpost htime hout in
theorem clock_outward (q : Y × U) (hq : 0≤q.2.val) :
    clock I J U f cap hcapOpen hcover T n (f q) = q.2.val := by
  have htv (k : ℕ) : (tau^[k] q).2=q.2 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',htime,ih]
  have hcomm : Function.Semiconj f tau T := fun q => (hpost q).symm
  have hraw (k : ℕ) : rawClock I J U f cap hcapOpen hcover (T^[k] (f q))=q.2.val := by
    rw [←hcomm.iterate_right k q]
    rw [rawClock_posted I J U f hfull cap hcapOpen hcover _ (hout _ (by rw [htv];exact hq))]
    rw [htv]
  unfold clock GG39bFiniteOrbit.orbitSum
  simp only [hraw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt hn)),one_mul]

include hn in
theorem clock_lower (lower : ℝ) (hlower : lower≤0)
    (hU : ∀ t : U, lower≤t.val) (p : M) :
    lower≤clock I J U f cap hcapOpen hcover T n p := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (ne_of_gt hn)
  have hnR : 0≤(n:ℝ) := Nat.cast_nonneg n
  have hs : (n:ℝ)*lower≤GG39bFiniteOrbit.orbitSum T n (rawClock I J U f cap hcapOpen hcover) p := by
    unfold GG39bFiniteOrbit.orbitSum
    calc
      (n:ℝ)*lower = ∑ j : Fin n, lower := by simp
      _ ≤ ∑ j : Fin n, rawClock I J U f cap hcapOpen hcover (T^[j.val] p) :=
        Finset.sum_le_sum (fun j _ => rawClock_lower I J U f cap hcapOpen hcover lower hlower hU _)
  change lower≤(n:ℝ)⁻¹*GG39bFiniteOrbit.orbitSum T n (rawClock I J U f cap hcapOpen hcover) p
  calc
    lower = (n:ℝ)⁻¹*((n:ℝ)*lower) := by rw [←mul_assoc,inv_mul_cancel₀ hn0,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hnR)

/-- Actual positive weight, on the same original scalar rate. -/
def value (delta : ℝ) (p : M) : ℝ := Real.exp (delta * clock I J U f cap hcapOpen hcover T n p)

theorem value_positive (delta : ℝ) (p : M) : 0<value I J U f cap hcapOpen hcover T n delta p :=
  Real.exp_pos _

include hT in
theorem value_smooth (delta : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (value I J U f cap hcapOpen hcover T n delta) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (clock_smooth I J U f cap hcapOpen hcover T hT n))

include period in
theorem value_iterate (delta : ℝ) (k : ℕ) (p : M) :
    value I J U f cap hcapOpen hcover T n delta (T^[k] p) =
      value I J U f cap hcapOpen hcover T n delta p := by
  unfold value
  rw [clock_iterate I J U f cap hcapOpen hcover T n period]

include hfull hn hpost htime hout in
theorem value_outward (delta : ℝ) (q : Y × U) (hq : 0≤q.2.val) :
    value I J U f cap hcapOpen hcover T n delta (f q) = Real.exp (delta*q.2.val) := by
  unfold value
  rw [clock_outward I J U f hfull cap hcapOpen hcover T n hn tau hpost htime hout q hq]

include hn in
theorem decay_value_bound (delta : ℝ) (hdelta : 0≤delta)
    (lower : ℝ) (hlower : lower≤0) (hU : ∀ t : U, lower≤t.val) (p : M) :
    value I J U f cap hcapOpen hcover T n (-delta) p ≤ Real.exp (-delta*lower) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left
    (clock_lower I J U f cap hcapOpen hcover T n hn lower hlower hU p)
    (neg_nonpos.mpr hdelta)

/-- A global smooth positive scalar becomes the original native BaseWeight
on precisely the supplied genuine chart cover. -/
def nativeBaseWeight
    {E0 : Type u} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {H0 : Type v} [TopologicalSpace H0]
    {M0 : Type b} [TopologicalSpace M0] [ChartedSpace H0 M0]
    (I0 : ModelWithCorners ℝ E0 H0) {dim0 : ℕ} {index0 : Type b}
    (charts0 : index0 → PartialDiffeomorph I0 𝓘(ℝ,NativeE dim0) M0 (NativeE dim0) ∞)
    (covers0 : ∀ p : M0, ∃ i, p∈(charts0 i).source)
    (f0 : M0 → ℝ) (positive0 : ∀ p, 0<f0 p)
    (smooth0 : ContMDiff I0 𝓘(ℝ) ∞ f0) :
    BaseWeight (ofDiffeomorphicCover I0 charts0 covers0) where
  val := f0
  pos := positive0
  smooth i := by
    change ContDiffOn ℝ ∞ (fun z => f0 ((charts0 i).symm z)) (charts0 i).target
    exact contMDiffOn_iff_contDiffOn.mp
      (smooth0.comp_contMDiffOn (charts0 i).symm.contMDiffOn)

#print axioms nativeBaseWeight
#print axioms decay_value_bound
#print axioms rawClock_smooth
#print axioms clock_outward
#print axioms value_smooth
#print axioms value_iterate
#print axioms value_outward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualPostedWeight
