import KnotHolonomy.ContractRevision20261109.SourceNormalDeckAction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Finite averaging for the SAME original deck character and all
covariant slots. It fixes the original physical pullback exactly and
turns arbitrary smooth model tensors into equivariant smooth tensors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceNormalDeckAverage
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open SourceNormalDeckAlgebra SourceNormalDeckAction
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

def deckPullLinear (p : ℕ) (k : ℤ) :
    (Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) →ₗ[ℝ]
      (Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) where
  toFun := deckPull E C k
  map_add' f g := by funext z; simp only [deckPull,Pi.add_apply,map_add]
  map_smul' a f := by funext z; simp only [deckPull,Pi.smul_apply,map_smul,RingHom.id_apply]

theorem deckPullLinear_apply {p : ℕ} (k : ℤ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    deckPullLinear E C p k f=deckPull E C k f := rfl

def normalDeckAverage (p : ℕ) :
    (Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) →ₗ[ℝ]
      (Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  (nu : ℝ)⁻¹ • ∑ k ∈ Finset.range nu, deckPullLinear E C p (k : ℤ)

theorem normalDeckAverage_apply {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    normalDeckAverage E C p f=(nu : ℝ)⁻¹ • ∑ k ∈ Finset.range nu, deckPull E C (k : ℤ) f := by
  simp only [normalDeckAverage,LinearMap.smul_apply,LinearMap.sum_apply,deckPullLinear_apply]

theorem deckPull_sum_shift {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    (∑ k ∈ Finset.range nu, deckPull E C ((k+1 : ℕ) : ℤ) f)=
      ∑ k ∈ Finset.range nu, deckPull E C (k : ℤ) f := by
  apply add_right_cancel (b := deckPull E C 0 f)
  calc
    _ = ∑ k ∈ Finset.range (nu+1),deckPull E C (k : ℤ) f :=
      (Finset.sum_range_succ' (fun k : ℕ => deckPull E C (k : ℤ) f) nu).symm
    _ = (∑ k ∈ Finset.range nu,deckPull E C (k : ℤ) f)+deckPull E C (nu : ℤ) f :=
      Finset.sum_range_succ _ _
    _ = _ := by rw [deckPull_order,deckPull_zero]

theorem normalDeckAverage_generator {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    deckPull E C 1 (normalDeckAverage E C p f)=normalDeckAverage E C p f := by
  rw [normalDeckAverage_apply]
  change deckPullLinear E C p 1 ((nu : ℝ)⁻¹ • ∑ k ∈ Finset.range nu,
    deckPull E C (k : ℤ) f)=_
  rw [map_smul,map_sum]
  congr 1
  calc
    _ = ∑ k ∈ Finset.range nu,deckPull E C ((k+1 : ℕ) : ℤ) f := by
      apply Finset.sum_congr rfl
      intro k hk
      simpa only [deckPullLinear_apply,Nat.cast_add,Nat.cast_one,add_comm] using
        deckPull_add E C 1 (k : ℤ) f
    _ = _ := deckPull_sum_shift E C f

theorem normalDeckAverage_nat_fixed {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (n : ℕ) :
    deckPull E C (n : ℤ) (normalDeckAverage E C p f)=normalDeckAverage E C p f := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using deckPull_zero E C (normalDeckAverage E C p f)
  | succ n ih =>
    rw [Nat.cast_succ,← deckPull_add,normalDeckAverage_generator,ih]

theorem normalDeckAverage_fixed {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (k : ℤ) :
    deckPull E C k (normalDeckAverage E C p f)=normalDeckAverage E C p f := by
  cases k with
  | ofNat n => exact normalDeckAverage_nat_fixed E C f n
  | negSucc n =>
    have h := deckPull_add E C (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ)
      (normalDeckAverage E C p f)
    rw [normalDeckAverage_nat_fixed,neg_add_cancel,deckPull_zero] at h
    exact h

theorem normalDeckAverage_equivariant {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (k : ℤ) (z : Model 4) (v : Fin p → Model 4) :
    normalDeckAverage E C p f (deckCoordinates nu k z)
      (fun i => deckCoordinates nu k (v i))=
        C.isotropy k (normalDeckAverage E C p f z v) := by
  have h := congrArg (fun F => F z v) (normalDeckAverage_fixed E C f k)
  change C.isotropy (-k) (normalDeckAverage E C p f (deckCoordinates nu k z)
    (fun i => deckCoordinates nu k (v i)))=normalDeckAverage E C p f z v at h
  apply (C.isotropy (-k)).injective
  rw [h,isotropy_neg_cancel]

set_option backward.isDefEq.respectTransparency true in
theorem normalDeckAverage_smooth {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (normalDeckAverage E C p f) := by
  rw [normalDeckAverage_apply]
  have h : ContDiff ℝ ∞ (fun z => ∑ k ∈ Finset.range nu,deckPull E C (k : ℤ) f z) := by
    apply ContDiff.sum
    intro k hk
    exact deckPull_smooth E C (k : ℤ) f hf
  have he : ((nu : ℝ)⁻¹ • ∑ k ∈ Finset.range nu,deckPull E C (k : ℤ) f) =
      (fun z => (nu : ℝ)⁻¹ • ∑ k ∈ Finset.range nu,deckPull E C (k : ℤ) f z) := by
    funext z
    simp only [Pi.smul_apply,Finset.sum_apply]
  rw [he]
  exact h.const_smul ((nu : ℝ)⁻¹)

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

theorem normalDeckAverage_actual_pullback (s : Completion.Surface d) {p : ℕ}
    (T : CovariantTensor S.bundle p) :
    normalDeckAverage S.bundle (S.atlas.charts s) p (nativeNormalTensorPullback S s T)=
      nativeNormalTensorPullback S s T := by
  rw [normalDeckAverage_apply]
  simp_rw [actualNormalTensorPullback_deck_fixed]
  rw [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ]
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (S.atlas.charts s).positive_order.ne'
  funext z
  apply ContinuousMultilinearMap.ext
  intro v
  change (nu : ℝ)⁻¹ • ((nu : ℝ) • (nativeNormalTensorPullback S s T z v)) = _
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul]

#print axioms normalDeckAverage_actual_pullback
#print axioms normalDeckAverage_equivariant
end KnotHolonomy.ContractRevision20261109.SourceNormalDeckAverage

/-! Bounded L2 action of the actual original finite deck group.
No target regularity or density is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceNormalDeckLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open SourceNormalDeckAlgebra SourceNormalDeckAction SourceNormalDeckAverage
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

theorem actualDeckCoordinates_measurePreserving (nu : ℕ) (k : ℤ) :
    MeasurePreserving (deckCoordinates nu k) (volume : Measure (Model 4)) volume :=
  (actualDeckIsometry nu k).measurePreserving

theorem deckPull_memLp {p : ℕ} (k : ℤ)
    {f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel}
    (hf : MemLp f 2 volume) : MemLp (deckPull E C k f) 2 volume :=
  (deckTensorLinear E C p k).comp_memLp'
    (hf.comp_measurePreserving (actualDeckCoordinates_measurePreserving nu k))

def deckPullLp (p : ℕ) (k : ℤ) :
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) 2
      (volume : Measure (Model 4)) →L[ℝ]
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) 2
      (volume : Measure (Model 4)) :=
  ((deckTensorLinear E C p k).compLpL 2 volume).comp
    ((Lp.compMeasurePreservingₗᵢ ℝ (deckCoordinates nu k)
      (actualDeckCoordinates_measurePreserving nu k)).toContinuousLinearMap)

theorem deckPullLp_toLp {p : ℕ} (k : ℤ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : MemLp f 2 volume) :
    deckPullLp E C p k (hf.toLp f)=(deckPull_memLp E C k hf).toLp (deckPull E C k f) := by
  change (deckTensorLinear E C p k).compLp
    (Lp.compMeasurePreserving (deckCoordinates nu k)
      (actualDeckCoordinates_measurePreserving nu k) (hf.toLp f)) = _
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  filter_upwards [(deckTensorLinear E C p k).coeFn_compLp
      ((hf.comp_measurePreserving (actualDeckCoordinates_measurePreserving nu k)).toLp
        (f ∘ deckCoordinates nu k)),
    (hf.comp_measurePreserving (actualDeckCoordinates_measurePreserving nu k)).coeFn_toLp,
    (deckPull_memLp E C k hf).coeFn_toLp] with z h1 h2 h3
  exact h1.trans ((congrArg (deckTensorLinear E C p k) h2).trans h3.symm)

def normalDeckAverageLp (p : ℕ) :
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) 2
      (volume : Measure (Model 4)) →L[ℝ]
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) 2
      (volume : Measure (Model 4)) :=
  (nu : ℝ)⁻¹ • ∑ k ∈ Finset.range nu, deckPullLp E C p (k : ℤ)

theorem normalDeckAverageLp_tendsto {p : ℕ}
    (f : ℕ → Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) 2
      (volume : Measure (Model 4)))
    (g : Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) 2
      (volume : Measure (Model 4))) (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => normalDeckAverageLp E C p (f n)) atTop
      (𝓝 (normalDeckAverageLp E C p g)) :=
  ((normalDeckAverageLp E C p).continuous.tendsto g).comp h

#print axioms deckPullLp_toLp
#print axioms normalDeckAverageLp_tendsto
end KnotHolonomy.ContractRevision20261109.SourceNormalDeckLp

/-! The literal smooth deck average agrees with its bounded L2 operator.
Consequently averaging convergent approximants preserves the SAME physical limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceNormalDeckAverageLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open SourceNormalDeckAlgebra SourceNormalDeckAction SourceNormalDeckAverage SourceNormalDeckLp

private theorem finiteSum_memLp {X V I : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] (mu : Measure X) (s : Finset I) (f : I → X → V)
    (hf : ∀ i, MemLp (f i) 2 mu) : MemLp (∑ i ∈ s, f i) 2 mu := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (Lp.memLp (0 : Lp V 2 mu)).ae_eq (Lp.coeFn_zero V 2 mu)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a).add ih

private theorem finiteSum_toLp {X V I : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] (mu : Measure X) (s : Finset I) (f : I → X → V)
    (hf : ∀ i, MemLp (f i) 2 mu) :
    (finiteSum_memLp mu s f hf).toLp (∑ i ∈ s,f i)=∑ i ∈ s,(hf i).toLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Lp.ext
    filter_upwards [(finiteSum_memLp mu ∅ f hf).coeFn_toLp,Lp.coeFn_zero V 2 mu] with x hx hz
    simpa only [Finset.sum_empty,Pi.zero_apply] using hx.trans hz.symm
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MemLp.toLp_add (hf a) (finiteSum_memLp mu s f hf),ih]

local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

theorem normalDeckAverage_memLp {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : MemLp f 2 volume) : MemLp (normalDeckAverage E C p f) 2 volume := by
  rw [normalDeckAverage_apply]
  exact (finiteSum_memLp volume (Finset.range nu) (fun k => deckPull E C (k : ℤ) f)
    (fun k => deckPull_memLp E C (k : ℤ) hf)).const_smul ((nu : ℝ)⁻¹)

theorem normalDeckAverageLp_toLp {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : MemLp f 2 volume) :
    normalDeckAverageLp E C p (hf.toLp f)=
      (normalDeckAverage_memLp E C f hf).toLp (normalDeckAverage E C p f) := by
  let hs := finiteSum_memLp volume (Finset.range nu) (fun k => deckPull E C (k : ℤ) f)
    (fun k => deckPull_memLp E C (k : ℤ) hf)
  calc
    _ = (nu : ℝ)⁻¹ • ∑ k ∈ Finset.range nu,deckPullLp E C p (k : ℤ) (hf.toLp f) := by
      simp only [normalDeckAverageLp,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
    _ = (nu : ℝ)⁻¹ • hs.toLp (∑ k ∈ Finset.range nu,deckPull E C (k : ℤ) f) := by
      rw [finiteSum_toLp volume (Finset.range nu) (fun k => deckPull E C (k : ℤ) f)
        (fun k => deckPull_memLp E C (k : ℤ) hf)]
      simp_rw [deckPullLp_toLp]
    _ = (hs.const_smul ((nu : ℝ)⁻¹)).toLp
        ((nu : ℝ)⁻¹ • ∑ k ∈ Finset.range nu,deckPull E C (k : ℤ) f) := by
      rw [MemLp.toLp_const_smul]
    _ = _ := by
      apply MemLp.toLp_congr
      exact Eventually.of_forall (fun z => congrFun (normalDeckAverage_apply E C f).symm z)

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

theorem normalDeckAverageLp_actual_pullback (s : Completion.Surface d) {p : ℕ}
    (T : CovariantTensor S.bundle p) (hT : MemLp (nativeNormalTensorPullback S s T) 2 volume) :
    normalDeckAverageLp S.bundle (S.atlas.charts s) p (hT.toLp (nativeNormalTensorPullback S s T))=
      hT.toLp (nativeNormalTensorPullback S s T) := by
  rw [normalDeckAverageLp_toLp]
  apply MemLp.toLp_congr
  exact Eventually.of_forall (fun z => congrFun (normalDeckAverage_actual_pullback S s T) z)

theorem normalDeckAverage_same_physical_L2_limit (s : Completion.Surface d) {p : ℕ}
    (T : CovariantTensor S.bundle p) (hT : MemLp (nativeNormalTensorPullback S s T) 2 volume)
    (f : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ∀ n, MemLp (f n) 2 volume)
    (h : Tendsto (fun n => (hf n).toLp (f n)) atTop
      (𝓝 (hT.toLp (nativeNormalTensorPullback S s T)))) :
    Tendsto (fun n => (normalDeckAverage_memLp S.bundle (S.atlas.charts s) (f n) (hf n)).toLp
      (normalDeckAverage S.bundle (S.atlas.charts s) p (f n))) atTop
      (𝓝 (hT.toLp (nativeNormalTensorPullback S s T))) := by
  have hh := normalDeckAverageLp_tendsto S.bundle (S.atlas.charts s) _ _ h
  rw [normalDeckAverageLp_actual_pullback] at hh
  simpa only [normalDeckAverageLp_toLp] using hh

#print axioms normalDeckAverage_same_physical_L2_limit
end KnotHolonomy.ContractRevision20261109.SourceNormalDeckAverageLp
