import GeometryPhysicalMeasure
import NativeSites036
import ActualJacobian
import TwistedMatrix
import SaturatedSets
import K036RetainedPhysical
import P043SourceIncomingCanonicalReadPrefix
import P043GlobalOriginalCylinderOutgoingCoreReadback
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 470000000

open Set Function Filter MeasureTheory
open scoped _root_.Topology BigOperators ENNReal

open Bundle Manifold
open scoped Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure

open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalGraphsHaveTheSameMetricClosure

universe u v w z

theorem graph_down :
  ∀ {X : Type u} {Y : Type v} {V : Type w} {W : Type z}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : Submodule ℝ X) (Q : Submodule ℝ Y)
    (U : Submodule ℝ V) (H : Submodule ℝ W) (D' : U →L[ℝ] H)
    (IX : P ≃ₗᵢ[ℝ] U) (IY : Q ≃ₗᵢ[ℝ] H)
    (G : Set (X × Y)) (G' : Set (V × W)),
    IsClosed (P : Set X) → IsClosed (Q : Set Y) →
    G = (fun z : U × H => ((IX.symm z.1).val,(IY.symm z.2).val)) ''
      ((fun z : U × H => (z.1.val,z.2.val)) ⁻¹' G') →
    range (fun x : U => (x.val,(D' x).val)) = closure G' →
    D'.IsFredholm →
    ∃ D : P →L[ℝ] Q, range (fun x : P => (x.val,(D x).val)) = closure G ∧
      D.IsFredholm ∧ D.index = D'.index := by
  intro X Y V W _ _ _ _ _ _ _ _ P Q U H D' IX IY G G' hp hq hc hD' hf
  let A := IX.toContinuousLinearEquiv
  let B := IY.symm.toContinuousLinearEquiv
  let D := B.toContinuousLinearMap.comp (D'.comp A.toContinuousLinearMap)
  let e : U × H → V × W := fun z => (z.1.val,z.2.val)
  let f : U × H → X × Y := fun z => ((IX.symm z.1).val,(IY.symm z.2).val)
  have he : Topology.IsEmbedding e :=
    Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal
  have hfc : Topology.IsClosedEmbedding f :=
    (hp.isClosedEmbedding_subtypeVal.comp A.symm.toHomeomorph.isClosedEmbedding).prodMap
      (hq.isClosedEmbedding_subtypeVal.comp B.toHomeomorph.isClosedEmbedding)
  have hs : e '' (e ⁻¹' G') = G' := by
    apply Set.Subset.antisymm (image_preimage_subset _ _)
    intro z hz
    have hz' : z ∈ range (fun x : U => (x.val,(D' x).val)) := by
      rw [hD']
      exact subset_closure hz
    obtain ⟨x,rfl⟩ := hz'
    exact ⟨(x,D' x),hz,rfl⟩
  refine ⟨D,?_,B.isFredholm.comp (hf.comp A.isFredholm),?_⟩
  · change G = f '' (e ⁻¹' G') at hc
    rw [hc,hfc.closure_image_eq,he.closure_eq_preimage_closure_image,hs,← hD']
    apply Set.ext
    intro z
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨(IX x,D' (IX x)),⟨IX x,rfl⟩,?_⟩
      change ((IX.symm (IX x)).val,(D x).val) = (x.val,(D x).val)
      rw [IX.symm_apply_apply]
    · rintro ⟨⟨v,w⟩,⟨t,ht⟩,rfl⟩
      have hv : v = t := Subtype.ext (congrArg Prod.fst ht.symm)
      have hw : w = D' t := Subtype.ext (congrArg Prod.snd ht.symm)
      subst v
      subst w
      refine ⟨IX.symm t,?_⟩
      change ((IX.symm t).val,(IY.symm (D' (IX (IX.symm t)))).val) =
        ((IX.symm t).val,(IY.symm (D' t)).val)
      rw [IX.apply_symm_apply]
  · dsimp only [D]
    rw [B.isFredholm.index_comp (hf.comp A.isFredholm),hf.index_comp A.isFredholm,
      show B.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective B.bijective,
      show A.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective A.bijective,
      zero_add,add_zero]

set_option maxHeartbeats 2000000

section Relation

variable {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem dense_first (P : Submodule ℝ X) (Q : Submodule ℝ Y) (R : X → Y → Prop)
    (A : Set X) (hp : (P : Set X) = closure A)
    (h : ∀ a ∈ A, ∃ b : Q, R a b.val) :
    Dense {x : P | ∃ y : Q, R x.val y.val} := by
  intro x
  have hx : x.val ∈ closure A := by rw [← hp]; exact x.property
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hx
  let t (j : ℕ) : P := ⟨s j,show s j ∈ (P : Set X) by rw [hp]; exact subset_closure (hs j)⟩
  exact mem_closure_iff_seq_limit.mpr ⟨t,fun j => h _ (hs j),tendsto_subtype_rng.mpr ht⟩

/-- The relation on the target need not explicitly record self-duality.
Both members of a pair already belong to the prescribed closed submodules. -/
private theorem paired_equiv [CompleteSpace X] [CompleteSpace Y]
    (P : Submodule ℝ X) (Q : Submodule ℝ Y) (R : X → Y → Prop)
    (A : Set X) (B : Set Y)
    (hp : (P : Set X) = closure A) (hq : (Q : Set Y) = closure B)
    (h₁ : ∀ x ∈ A, ∃ y : Q, R x y.val) (h₂ : ∀ y ∈ B, ∃ x : P, R x.val y)
    (hplus : ∀ {x a y b}, R x y → R a b → R (x+a) (y+b))
    (hsmul : ∀ (c : ℝ) {x y}, R x y → R (c • x) (c • y))
    (hn : ∀ {x y}, R x y → ‖y‖ = ‖x‖) :
    ∃ I : P ≃ₗᵢ[ℝ] Q,
      (∀ x : P, ∀ y : Q, R x.val y.val → I x = y) ∧
      (∀ x : P, (x.val,(I x).val) ∈ closure {p : X × Y | R p.1 p.2}) := by
  have hd := dense_first P Q R A hp h₁
  have hd' := dense_first Q P (fun y x => R x y) B hq h₂
  have hzero : R 0 0 := by
    obtain ⟨x,y,h⟩ := hd.nonempty
    simpa only [zero_smul] using hsmul 0 h
  let D : Submodule ℝ (P × Q) := {
    carrier := {p : P × Q | R p.1.val p.2.val}
    zero_mem' := hzero
    add_mem' := fun h h' => hplus h h'
    smul_mem' := fun c _ h => hsmul c h }
  let i : D →ₗ[ℝ] P := (LinearMap.fst ℝ P Q).comp D.subtype
  let j : D →ₗ[ℝ] Q := (LinearMap.snd ℝ P Q).comp D.subtype
  have di : DenseRange i := by
    apply hd.mono
    rintro x ⟨y,hy⟩
    exact ⟨⟨(x,y),hy⟩,rfl⟩
  have dj : DenseRange j := by
    apply hd'.mono
    rintro y ⟨x,hx⟩
    exact ⟨⟨(x,y),hx⟩,rfl⟩
  have cp : IsClosed (P : Set X) := by rw [hp]; exact isClosed_closure
  have cq : IsClosed (Q : Set Y) := by rw [hq]; exact isClosed_closure
  let _ : CompleteSpace P := cp.isComplete.completeSpace_coe
  let _ : CompleteSpace Q := cq.isComplete.completeSpace_coe
  let L := LinearEquiv.refl ℝ D
  have hL (d : D) : ‖j (L d)‖ = ‖i d‖ := hn d.property
  let I := L.extendOfIsometry i j di dj hL
  have he (x : P) (y : Q) (h : R x.val y.val) : I x = y :=
    LinearEquiv.extendOfIsometry_eq L i j di dj hL (⟨(x,y),h⟩ : D)
  refine ⟨I,he,?_⟩
  intro x
  let f : P → X × Y := fun z => (z.val,(I z).val)
  have hf : Continuous f := continuous_subtype_val.prodMk
    (continuous_subtype_val.comp I.continuous)
  have hm : MapsTo f {x : P | ∃ y : Q, R x.val y.val} {z : X × Y | R z.1 z.2} := by
    rintro x ⟨y,h⟩
    change R x.val (I x).val
    rwa [he x y h]
  exact hm.closure hf (hd x)

end Relation

/-- No pointwise inverse or measurable matrix field is required. The two residual norms are sufficient. -/
private theorem linked_defect {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [FirstCountableTopology A] [FirstCountableTopology B]
    {M : Type w} [MeasurableSpace M] {μ : Measure M}
    {E : Type z} {F : Type z} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (R : A → B → Prop)
    (f : A → Lp E 2 μ) (g : B → Lp F 2 μ) (hf : Continuous f) (hg : Continuous g)
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    (u : M → E) (v : M → F) (c : M → ℝ)
    (hr : ∀ a b, R a b → ∀ᵐ q ∂μ, ‖v q - c q • g b q‖ = ‖u q - c q • f a q‖)
    (a : A) (b : B) (h : (a,b) ∈ closure {p : A × B | R p.1 p.2}) :
    ((∀ᵐ q ∂μ, u q = c q • f a q) ↔ ∀ᵐ q ∂μ, v q = c q • g b q) := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp h
  have ht₁ : Tendsto (fun i => f (s i).1) atTop (𝓝 (f a)) := (hf.tendsto _).comp ht.fst_nhds
  have ht₂ : Tendsto (fun i => g (s i).2) atTop (𝓝 (g b)) := (hg.tendsto _).comp ht.snd_nhds
  obtain ⟨p,hp,hp'⟩ := (tendstoInMeasure_of_tendsto_Lp ht₁).exists_seq_tendsto_ae
  obtain ⟨r,h₀,hr'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ht₂.comp hp.tendsto_atTop)).exists_seq_tendsto_ae
  have ha : ∀ᵐ q ∂μ, ∀ i : ℕ, ‖v q - c q • g (s i).2 q‖ = ‖u q - c q • f (s i).1 q‖ :=
    ae_all_iff.2 (fun i => hr _ _ (hs i))
  have he : ∀ᵐ q ∂μ, ‖v q - c q • g b q‖ = ‖u q - c q • f a q‖ := by
    filter_upwards [hp',hr',ha] with q hq hq' hEq
    have hf₀ : Continuous (fun z : E => ‖u q - c q • z‖) := by fun_prop
    have hg₀ : Continuous (fun z : F => ‖v q - c q • z‖) := by fun_prop
    have hd : Tendsto (fun i => ‖u q - c q • f (s (p (r i))).1 q‖)
        atTop (𝓝 ‖u q - c q • f a q‖) :=
      (hf₀.tendsto (f a q)).comp (hq.comp h₀.tendsto_atTop)
    exact
      tendsto_nhds_unique ((hg₀.tendsto (g b q)).comp hq')
        (hd.congr' (Eventually.of_forall fun i => (hEq (p (r i))).symm))
  constructor
  · intro hu
    filter_upwards [he,hu] with q heq h
    rw [h,sub_self,norm_zero] at heq
    exact sub_eq_zero.mp (norm_eq_zero.mp heq)
  · intro hv
    filter_upwards [he,hv] with q heq h
    rw [h,sub_self,norm_zero] at heq
    exact sub_eq_zero.mp (norm_eq_zero.mp heq.symm)

private theorem paired_Lp_length {Ω : Type u} [MeasurableSpace Ω] {σ : Measure Ω}
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : Lp E 2 σ) (y : Lp F 2 σ)
    (h : ∀ᵐ q ∂σ, ‖y q‖ = ‖x q‖) : ‖y‖ = ‖x‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable y) (Lp.aestronglyMeasurable x) h)

private theorem paired_pi_length {ι : Type u} [Fintype ι]
    {E : ι → Type v} {F : ι → Type w}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    (x : PiLp 2 E) (y : PiLp 2 F)
    (h : ∀ i, ‖y i‖ = ‖x i‖) : ‖y‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2 F y, PiLp.norm_sq_eq_of_L2 E x]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun a : ℝ => a ^ 2) (h i))

private theorem scalar_row_add {n : ℕ} (w x y : Fin n → ℝ) (b : ℝ) :
    (∑ j, w j * (x j + b * y j)) = (∑ j, w j * x j) + b * ∑ j, w j * y j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_add, mul_left_comm (w j) b]

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}
  (S : ASDSetup.Raw.{u} d ν ω₀)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local notation "M" => ASDGeometry.Complement S.completion
local notation "ad" => ASDAdjoint.AdjointModel
local notation "g" => S.metricData.metric
local notation "cf" => ASDDomains.coefficientBasis
local notation "μ" => S.measure

private abbrev OldCore (p k : ℕ) :=
  ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint p k
private abbrev OldJet (p k : ℕ) := ASDDomains.JetSpace μ p k
private abbrev old (p k : ℕ) :=
  ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint p k
private abbrev ZeroCoordinate (p : ℕ) := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin ASDDomains.coefficientDimension)
private abbrev Tensor (p : ℕ) := ASDAdjoint.CovariantTensor S.bundle p
private abbrev OX := ASDLinearization.SourceSpace μ S.order
private abbrev OY := ASDLinearization.TargetSpace μ S.order
private abbrev OldRealizes := ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
  S.reference S.nativeAdjoint S.order S.weight
private abbrev OldTargets := ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas g μ
  S.reference S.nativeAdjoint S.order
private abbrev OldGraph := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas g μ
  S.reference S.nativeAdjoint S.order S.weight
private abbrev oldZ {p : ℕ} (T : Tensor S p) (j : ℕ) :=
  CovariantSobolev.weightedJet ad g S.nativeAdjoint.val cf (fun _ => 1) T j
private abbrev oldR {p : ℕ} (T : Tensor S p) : M → ZeroCoordinate p :=
  CovariantWeakSobolev.weightedTensor ad g cf (fun _ => 1) T

/-- Shared FullContracts language. The main source proves this before use. -/
private def MainEvidence : Prop :=
  (∀ (p : ℕ) (T : Tensor S p), CovariantSobolev.SmoothTensor ad T →
    ∀ j : ℕ, AEStronglyMeasurable (oldZ S T j) μ) ∧
  ∀ (p k : ℕ),
    (∀ a b : OldCore S p k, ∃ t : OldCore S p k,
      t.val.val = a.val.val + b.val.val ∧ old S p k t = old S p k a + old S p k b) ∧
    ∀ (c : ℝ) (a : OldCore S p k), ∃ t : OldCore S p k,
      t.val.val = c • a.val.val ∧ old S p k t = c • old S p k a

private theorem old_zero_value {p : ℕ} (t : Tensor S p) (q : M) :
    oldZ S t 0 q = oldR S t q := by
  have hz (v : Fin p → TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ad g S.nativeAdjoint.val t 0 q v = t q v := by
    change t q (fun i => FiberBundle.extend (Model 4) (v i) q) = t q v
    exact congrArg (t q) (funext fun i => FiberBundle.extend_apply_self (Model 4) (v i))
  apply PiLp.ext
  intro i
  exact congrArg (fun z : ASDAdjoint.Fiber S.bundle q =>
    1 * CovariantSobolev.metricFiberCoefficient ad cf q z i.2)
    (hz (fun j => CovariantSobolev.metricFrame g q (i.1 j)))

private theorem old_zero (p k : ℕ) (a : OldCore S p k) :
    ∀ᵐ q ∂μ, old S p k a 0 q = oldR S a.val.val q := by
  have h : ∀ᵐ q ∂μ, old S p k a 0 q = oldZ S a.val.val 0 q :=
    (a.val.property.2 0).coeFn_toLp
  exact h.mono fun q hq => hq.trans (old_zero_value S a.val.val q)

private theorem coefficient_add (q : M) (v w : ASDAdjoint.Fiber S.bundle q)
    (b : ℝ) (i : Fin ASDDomains.coefficientDimension) :
    CovariantSobolev.metricFiberCoefficient ad cf q (v + b • w) i =
      CovariantSobolev.metricFiberCoefficient ad cf q v i +
      b * CovariantSobolev.metricFiberCoefficient ad cf q w i := by
  unfold CovariantSobolev.metricFiberCoefficient
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact scalar_row_add _ _ _ b

private theorem old_residual {p : ℕ} (r U : Tensor S p) (q : M) (c : ℝ) :
    oldR S (r + (-c) • U) q = oldR S r q - c • oldR S U q := by
  rw [sub_eq_add_neg, ← neg_smul]
  apply PiLp.ext
  intro i
  let e : Fin p → TangentSpace (𝓡 4) q := fun j => CovariantSobolev.metricFrame g q (i.1 j)
  change 1 * CovariantSobolev.metricFiberCoefficient ad cf q (r q e + (-c) • U q e) i.2 =
    1 * CovariantSobolev.metricFiberCoefficient ad cf q (r q e) i.2 +
    (-c) * (1 * CovariantSobolev.metricFiberCoefficient ad cf q (U q e) i.2)
  simp only [one_mul]
  exact coefficient_add S q (r q e) (U q e) (-c) i.2

private abbrev RevCore (p k : ℕ) :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
    S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint p k
private abbrev RevJet (p k : ℕ) :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace μ p k
private abbrev rev (p k : ℕ) :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
    S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint p k
private abbrev RX := KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace μ S.order
private abbrev RY := KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace μ S.order
private abbrev RevTargets :=
  KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
    S.bundle S.adjoint S.atlas g μ S.reference S.nativeAdjoint S.order
private abbrev RevGraph := KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph
  S.bundle S.adjoint S.atlas g μ S.reference S.nativeAdjoint S.order S.weight
private abbrev revZ {p : ℕ} (T : Tensor S p) (j : ℕ) :=
  KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
    ad g S.nativeAdjoint.val cf (fun _ => 1) T j
private abbrev revR {p : ℕ} (T : Tensor S p) :=
  KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    ad g cf (fun _ => 1) T

/-- Call the pinned E21 frame theorem directly. No P036 analytic import. -/
private theorem smooth_weightedJet_measurable {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (n : ℕ) :
    Measurable (ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) T n) := by
  let _ := S.completion.ambientT2
  let G0 := basisFiberGram ASDDomains.coefficientBasis
  have hG : ∀ (a x : ASDGeometry.Complement S.completion)
      (hx : x ∈ ContractRevision20261020.NativeFixedChartTensorAssembly.nativeTensorChartBase
        (n := 4) (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel a),
      basisFiberGram (fixedFiberBasis (n := 4) (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel ASDDomains.coefficientBasis a x hx) = G0 := by
    intro a x hx
    exact fixedAdjointFiberGram_constant S.bundle S.adjoint ASDDomains.coefficientBasis a x hx
  exact weightedJet_measurable_of_fixed_fiber_gram ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis S.nativeAdjoint.val S.nativeAdjoint.property.1
    G0 hG (fun _ => 1) measurable_const T hT n

private theorem same_norm {p : ℕ} (T : Tensor S p) (hT : CovariantSobolev.SmoothTensor ad T)
    (j : ℕ) (q : M) : ‖revZ S T j q‖ = ‖oldZ S T j q‖ := by
  let _ := S.completion.ambientT2
  exact KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
    ad g S.nativeAdjoint.val cf S.nativeAdjoint.property.1 (fun _ => 1) T hT j q

private def to_rev (p k : ℕ) (a : OldCore S p k) : RevCore S p k :=
  ⟨⟨a.val.val,a.val.property.1,fun j =>
    (a.val.property.2 j).mono
      (smooth_weightedJet_measurable S a.val.val a.val.property.1 j.val).aestronglyMeasurable
      (Eventually.of_forall fun q => (same_norm S a.val.val a.val.property.1 j.val q).le)⟩,a.property⟩

private def to_old (hm : MainEvidence S) (p k : ℕ) (a : RevCore S p k) : OldCore S p k :=
  ⟨⟨a.val.val,a.val.property.1,fun j =>
    (a.val.property.2 j).mono (hm.1 p a.val.val a.val.property.1 j.val)
      (Eventually.of_forall fun q => (same_norm S a.val.val a.val.property.1 j.val q).ge)⟩,a.property⟩

private theorem rev_zero (p k : ℕ) (b : RevCore S p k) :
    ∀ᵐ q ∂μ, rev S p k b 0 q = revR S b.val.val q := by
  have h : ∀ᵐ q ∂μ, rev S p k b 0 q = revZ S b.val.val 0 q :=
    (b.val.property.2 0).coeFn_toLp
  have he : revZ S b.val.val 0 = revR S b.val.val :=
    nativeWeightedJet_order_zero S.bundle S.adjoint g S.reference S.nativeAdjoint b.val.val
  exact h.mono fun q hq => hq.trans (congrFun he q)

private theorem rev_residual {p : ℕ} (r U : Tensor S p) (q : M) (c : ℝ) :
    revR S (r + (-c) • U) q = revR S r q - c • revR S U q := by
  unfold revR
  rw [KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_add,
    KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_smul,
    Pi.add_apply,Pi.smul_apply,neg_smul,sub_eq_add_neg]

private theorem same_defect {p : ℕ} (r U : Tensor S p) (q : M) (c : ℝ) :
    ‖revR S r q - c • revR S U q‖ = ‖oldR S r q - c • oldR S U q‖ := by
  rw [← rev_residual, ← old_residual]
  unfold revR oldR
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]

private def JetLink (p k : ℕ) (x : OldJet S p k) (y : RevJet S p k) : Prop :=
  ∃ (a : OldCore S p k) (b : RevCore S p k),
    x = old S p k a ∧ y = rev S p k b ∧ a.val.val = b.val.val

private theorem linked_add (hm : MainEvidence S) {p k : ℕ}
    {x x' : OldJet S p k} {y y' : RevJet S p k}
    (h : JetLink S p k x y) (h' : JetLink S p k x' y') :
    JetLink S p k (x+x') (y+y') := by
  obtain ⟨a,b,rfl,rfl,he⟩ := h
  obtain ⟨a',b',rfl,rfl,he'⟩ := h'
  obtain ⟨z,hz,hval⟩ := (hm.2 p k).1 a a'
  refine ⟨z,revisedOrbifoldCoreAdd S.bundle S.atlas S.adjoint g μ
    S.reference.val.val S.nativeAdjoint p k b b',hval.symm,?_,?_⟩
  · exact (revisedJetMap_add S.bundle S.atlas S.adjoint g μ
      S.reference.val.val S.nativeAdjoint p k b b').symm
  rw [hz,he,he',revisedOrbifoldCoreAdd_value]
  funext q
  rfl

private theorem linked_smul (hm : MainEvidence S) {p k : ℕ}
    (c : ℝ) {x : OldJet S p k} {y : RevJet S p k} (h : JetLink S p k x y) :
    JetLink S p k (c • x) (c • y) := by
  obtain ⟨a,b,rfl,rfl,he⟩ := h
  obtain ⟨z,hz,hval⟩ := (hm.2 p k).2 c a
  refine ⟨z,revisedOrbifoldCoreSmul S.bundle S.atlas S.adjoint g μ
    S.reference.val.val S.nativeAdjoint p k c b,hval.symm,?_,?_⟩
  · exact (revisedJetMap_smul S.bundle S.atlas S.adjoint g μ
      S.reference.val.val S.nativeAdjoint p k c b).symm
  rw [hz,he,revisedOrbifoldCoreSmul_value]
  funext q
  rfl

private theorem linked_norm {p k : ℕ}
    {x : OldJet S p k} {y : RevJet S p k} (h : JetLink S p k x y) : ‖y‖ = ‖x‖ := by
  obtain ⟨a,b,rfl,rfl,he⟩ := h
  refine paired_pi_length (old S p k a) (rev S p k b) ?_
  intro j
  refine paired_Lp_length (old S p k a j) (rev S p k b j) ?_
  have ho : ∀ᵐ q ∂μ, old S p k a j q = oldZ S a.val.val j.val q :=
    (a.val.property.2 j).coeFn_toLp
  have hr : ∀ᵐ q ∂μ, rev S p k b j q = revZ S b.val.val j.val q :=
    (b.val.property.2 j).coeFn_toLp
  filter_upwards [hr,ho] with q hrq hoq
  exact (congrArg norm hrq).trans ((same_norm S b.val.val b.val.property.1 j.val q).trans
    (congrArg norm (hoq.trans (congrArg (fun t : Tensor S p => oldZ S t j.val q) he)).symm))

private theorem linked_zero_defect {p k : ℕ}
    {x : OldJet S p k} {y : RevJet S p k} (h : JetLink S p k x y)
    (r : Tensor S p) :
    ∀ᵐ q ∂μ, ‖revR S r q - S.weight q •
      (show EuclideanSpace ℝ ((Fin p → Fin 4) × Fin (Module.finrank ℝ ad)) from y 0 q)‖ =
      ‖oldR S r q - S.weight q • (show ZeroCoordinate p from x 0 q)‖ := by
  obtain ⟨a,b,rfl,rfl,he⟩ := h
  filter_upwards [old_zero S p k a,rev_zero S p k b] with q ho hr
  have hv := ho.trans (congrArg (fun t : Tensor S p => oldR S t q) he)
  exact (congrArg (fun z : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin (Module.finrank ℝ ad)) =>
    ‖revR S r q - S.weight q • z‖) hr).trans
      ((same_defect S r b.val.val q (S.weight q)).trans
        (congrArg (fun z : ZeroCoordinate p => ‖oldR S r q - S.weight q • z‖) hv.symm))

set_option maxHeartbeats 470000000

private theorem checkedExpected :
  ∀ {X : Type u} {Y : Type v} {V : Type w} {W : Type z}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : Submodule ℝ X) (Q : Submodule ℝ Y)
    (U : Submodule ℝ V) (H : Submodule ℝ W) (D' : U →L[ℝ] H)
    (IX : P ≃ₗᵢ[ℝ] U) (IY : Q ≃ₗᵢ[ℝ] H)
    (G : Set (X × Y)) (G' : Set (V × W)),
    IsClosed (P : Set X) → IsClosed (Q : Set Y) →
    G = (fun z : U × H => ((IX.symm z.1).val,(IY.symm z.2).val)) ''
      ((fun z : U × H => (z.1.val,z.2.val)) ⁻¹' G') →
    range (fun x : U => (x.val,(D' x).val)) = closure G' →
    D'.IsFredholm →
    ∃ D : P →L[ℝ] Q, range (fun x : P => (x.val,(D x).val)) = closure G ∧
      D.IsFredholm ∧ D.index = D'.index := graph_down.{u,v,w,z}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoPhysicalGraphsHaveTheSameMetricClosure
