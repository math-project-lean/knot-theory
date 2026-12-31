import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.FullContracts20261013.ASDSetup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter TopologicalSpace MeasureTheory KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology MeasureTheory
open Manifold
open scoped Manifold
open private originalMetricVolume_hasFinitePositiveNeighborhoods from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 900000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk
universe u

private theorem uniformAtZero {A : Type*} [TopologicalSpace A] [Zero A]
    {I : Type*} [TopologicalSpace I] [CompactSpace I] {Z : Type*} [TopologicalSpace Z]
    (f : I × A → Z) (hf : Continuous f) (W : Set Z) (ho : IsOpen W)
    (h0 : ∀ i, f (i,0) ∈ W) : ∃ V : Set A, IsOpen V ∧ 0 ∈ V ∧
      ∀ i : I, ∀ a ∈ V, f (i,a) ∈ W := by
  have h : (univ : Set I) ×ˢ ({0} : Set A) ⊆ f ⁻¹' W := by
    rintro ⟨i,a⟩ ⟨_,ha⟩
    change a = 0 at ha
    subst a
    exact h0 i
  obtain ⟨U,V,_,hv,hu,hv0,hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (ho.preimage hf) h
  exact ⟨V,hv,hv0 rfl,fun i a ha => hsub (show (i,a) ∈ U ×ˢ V from ⟨hu (mem_univ i),ha⟩)⟩

private theorem chargeTwoCoordinate
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    (K : Submodule ℝ A) (hK : IsClosed (K : Set A)) (e : K ≃L[ℝ] ℂ)
    (ρ : ℂ → A →L[ℝ] A) (hc : Continuous (fun p : Circle × A => ρ p.1 p.2))
    (hm : ∀ w v : Circle, ∀ a, ρ (w * v : Circle) a = ρ w (ρ v a))
    (hw : ∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) :
    ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) := by
  classical
  letI : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr hK.isComplete
  let κ₀ := e.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  have hκ₀ (z : ℂ) : κ₀ (e.symm z).val = z := by
    change e (K.orthogonalProjectionOnto (e.symm z).val) = z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,e.apply_symm_apply]
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  let ν := Measure.haarMeasure (⊤ : PositiveCompacts Circle)
  letI : IsProbabilityMeasure ν := IsProbabilityMeasure.mk Measure.haarMeasure_self
  let f : Circle × A → ℂ := fun p => ((p.1 : ℂ)^2)⁻¹ * κ₀ (ρ p.1 p.2)
  have hcc : Continuous (fun p : Circle × A => (p.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous f :=
    ((hcc.pow 2).inv₀ (fun p => pow_ne_zero 2 p.1.coe_ne_zero)).mul (κ₀.continuous.comp hc)
  have hi (a : A) : Integrable (fun w : Circle => f (w,a)) ν :=
    integrableOn_univ.mp ((hf.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      isCompact_univ)
  let M : A →ₗ[ℝ] ℂ := {
    toFun := fun a => ∫ w : Circle, f (w,a) ∂ν
    map_add' := by
      intro a b
      rw [← integral_add (hi a) (hi b)]
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by simp only [f,map_add,mul_add]
    map_smul' := by
      intro r a
      change (∫ w : Circle, f (w,r • a) ∂ν) = r • ∫ w : Circle, f (w,a) ∂ν
      rw [← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by simp only [f,map_smul,mul_smul_comm]
  }
  have hmc : Continuous M := by
    apply continuous_of_continuousAt_zero
    rw [Metric.continuousAt_iff]
    intro ε hε
    have he : 0 < ε/2 := half_pos hε
    obtain ⟨V,hv,hv0,hb⟩ := uniformAtZero f hf (Metric.ball 0 (ε/2)) Metric.isOpen_ball
      (fun w => by simp [f,he])
    obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hv 0 hv0
    refine ⟨d,hd,fun {a} ha => ?_⟩
    rw [map_zero,dist_zero_right]
    have hle : ∀ᵐ w : Circle ∂ν, ‖f (w,a)‖ ≤ ε/2 := Eventually.of_forall fun w =>
      le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hb w a (hsub ha))
    exact lt_of_le_of_lt (norm_integral_le_of_norm_le_const hle) (by simpa using half_lt_self hε)
  refine ⟨⟨M,hmc⟩,?_,?_⟩
  · intro z
    change (∫ w : Circle, f (w,(e.symm z).val) ∂ν) = z
    apply integral_eq_const
    refine Eventually.of_forall fun w => ?_
    change ((w : ℂ)^2)⁻¹ * κ₀ (ρ w (e.symm z).val) = z
    rw [hw,hκ₀,inv_mul_cancel_left₀ (pow_ne_zero 2 w.coe_ne_zero)]
  · intro w hw1 a
    let v : Circle := ⟨w,mem_sphere_zero_iff_norm.mpr hw1⟩
    change (∫ l : Circle, f (l,ρ v a) ∂ν) = (v : ℂ)^2 * ∫ l : Circle, f (l,a) ∂ν
    rw [← integral_mul_left_eq_self (μ := ν) (fun l : Circle => f (l,a)) v,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun l => ?_
    change ((l : ℂ)^2)⁻¹ * κ₀ (ρ l (ρ v a)) =
      (v : ℂ)^2 * (((↑(v*l) : ℂ)^2)⁻¹ * κ₀ (ρ (v*l : Circle) a))
    rw [← hm,mul_comm l v,Circle.coe_mul,mul_pow,mul_inv,← mul_assoc,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 v.coe_ne_zero),one_mul]

private theorem positiveRange {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) (Λ : B →L[ℝ] ℝ) (c : B)
    (hc : Λ c = 1) (hL : ∀ a, Λ (L a) = 0)
    (hcok : Module.finrank ℝ (B ⧸ L.range) = 1) : L.range = Λ.ker := by
  have hnc : L.range.mkQ c ≠ 0 := by
    intro hz
    have hcL : c ∈ L.range := (Submodule.Quotient.mk_eq_zero L.range).mp hz
    obtain ⟨a,ha⟩ := hcL
    exact one_ne_zero (hc.symm.trans ((congrArg Λ ha.symm).trans (hL a)))
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact hL a
  intro y hy
  change Λ y = 0 at hy
  obtain ⟨r,hr⟩ :=
    (finrank_eq_one_iff_of_nonzero' (L.range.mkQ c) hnc).mp hcok (L.range.mkQ y)
  have he : r • c - y ∈ L.range := by
    apply (Submodule.Quotient.mk_eq_zero L.range).mp
    change L.range.mkQ (r • c - y) = 0
    rw [map_sub,map_smul,hr,sub_self]
  obtain ⟨a,ha⟩ := he
  change L a = r • c - y at ha
  have h0 := hL a
  rw [ha,map_sub,map_smul,hc,hy,smul_eq_mul,mul_one,sub_zero] at h0
  rw [h0,zero_smul,zero_sub] at ha
  exact ⟨-a,by change L (-a) = y; rw [map_neg,ha,neg_neg]⟩

private theorem positiveStabilization {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (F : A → B) (L : A →L[ℝ] B) (Λ : B →L[ℝ] ℝ) (c : B)
    (κ : A →L[ℝ] ℂ) (e : L.ker ≃L[ℝ] ℂ)
    (hk : ∀ z, κ (e.symm z).val = z) (hc : Λ c = 1)
    (hL : ∀ a, Λ (L a) = 0) (hr : L.range = Λ.ker)
    (hf : HasFDerivAt F L 0) :
    ∃ T : (A × ℝ) ≃L[ℝ] (ℂ × B),
      (∀ a t, T (a,t) = (κ a, L a + t • c)) ∧
      HasFDerivAt (fun p : A × ℝ => (κ p.1, F p.1 + p.2 • c))
        T.toContinuousLinearMap (0,0) := by
  let fst := ContinuousLinearMap.fst ℝ A ℝ
  let ins := (ContinuousLinearMap.snd ℝ A ℝ).smulRight c
  let D := (κ.comp fst).prod (L.comp fst + ins)
  have hker : D.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨a,t⟩ h
    change (κ a, L a + t • c) = ((0 : ℂ),(0 : B)) at h
    obtain ⟨ha,ht⟩ := Prod.mk.inj h
    have ht0 := congrArg Λ ht
    rw [map_add,hL,map_smul,hc,map_zero,zero_add,smul_eq_mul,mul_one] at ht0
    subst t
    rw [zero_smul,add_zero] at ht
    let v : L.ker := ⟨a,ht⟩
    have he : e v = 0 := by
      have hv := hk (e v)
      rw [e.symm_apply_apply] at hv
      exact hv.symm.trans ha
    have hv0 : v = 0 := e.injective (he.trans (map_zero e).symm)
    have ha0 : a = 0 := congrArg Subtype.val hv0
    subst a
    exact Submodule.zero_mem _
  have hsurj : D.range = ⊤ := by
    apply eq_top_iff.mpr
    rintro ⟨z,y⟩ _
    have hy : y - Λ y • c ∈ L.range := by
      rw [hr]
      change Λ (y - Λ y • c) = 0
      rw [map_sub,map_smul,hc,smul_eq_mul,mul_one,sub_self]
    obtain ⟨a,ha⟩ := hy
    change L a = y - Λ y • c at ha
    let v := e.symm (z - κ a)
    have hv : L v.val = 0 := v.property
    have hkv : κ v.val = z - κ a := hk _
    refine ⟨(v.val+a,Λ y),?_⟩
    change (κ (v.val+a),L (v.val+a) + Λ y • c) = (z,y)
    rw [map_add,hkv,map_add,hv,zero_add,ha,sub_add_cancel,sub_add_cancel]
  refine ⟨ContinuousLinearEquiv.ofBijective D hker hsurj,fun _ _ => rfl,?_⟩
  change HasFDerivAt _ D (0,0)
  exact (κ.comp fst).hasFDerivAt.prodMk ((hf.comp (0,0) fst.hasFDerivAt).add ins.hasFDerivAt)

private theorem actualZeroDisk {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : A → B) (Λ : B →L[ℝ] ℝ) (c : B) (κ : A →L[ℝ] ℂ)
    (ρ : ℂ → A →L[ℝ] A)
    (hc : Continuous (fun p : Circle × A => ρ p.1 p.2))
    (hk : ∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a)
    (U₀ : Set A) (ho : IsOpen U₀) (hz : 0 ∈ U₀)
    (hinv : ∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ U₀, F a = 0 → ρ w a ∈ U₀ → F (ρ w a) = 0)
    (h0 : F 0 = 0) (hf : ContDiffAt ℝ 1 F 0)
    (haux : ∀ a (t : ℝ), Λ (F a + t • c) = t)
    (T : (A × ℝ) ≃L[ℝ] (ℂ × B))
    (hder : HasFDerivAt (fun p : A × ℝ => (κ p.1, F p.1 + p.2 • c))
      T.toContinuousLinearMap (0,0)) :
    ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧
      let D := {k : ℂ | ‖k‖₊ < ε}
      ContinuousOn ξ D ∧ ξ 0 = 0 ∧
      (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
      (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) := by
  let Γ : A × ℝ → ℂ × B := fun p => (κ p.1, F p.1 + p.2 • c)
  let fst := ContinuousLinearMap.fst ℝ A ℝ
  let ins := (ContinuousLinearMap.snd ℝ A ℝ).smulRight c
  have hΓ : ContDiffAt ℝ 1 Γ (0,0) :=
    (κ.comp fst).contDiff.contDiffAt.prodMk
      ((hf.comp (0,0) fst.contDiff.contDiffAt).add ins.contDiff.contDiffAt)
  let E := hΓ.toOpenPartialHomeomorph Γ (f' := T) hder one_ne_zero
  have hE : ((0 : A),(0 : ℝ)) ∈ E.source :=
    hΓ.mem_toOpenPartialHomeomorph_source (f' := T) hder one_ne_zero
  have he0 : E (0,0) = (0,0) := by
    change (κ 0,F 0 + (0 : ℝ) • c) = (0,0)
    rw [map_zero,h0,zero_smul,add_zero]
  have ht0 : ((0 : ℂ),(0 : B)) ∈ E.target := he0 ▸ E.map_source hE
  let O := U₀ ∩ (fun a : A => (a,(0 : ℝ))) ⁻¹' E.source
  have hO : IsOpen O := ho.inter (E.open_source.preimage (continuous_id.prodMk continuous_const))
  have hO0 : (0 : A) ∈ O := ⟨hz,hE⟩
  obtain ⟨W,hw,hw0,hW⟩ := uniformAtZero _ hc O hO (by
    intro w
    change ρ w 0 ∈ O
    rw [map_zero]
    exact hO0)
  let ζ : ℂ → A × ℝ := fun k => E.symm (k,0)
  let ξ : ℂ → A := fun k => (ζ k).1
  have hζ0 : ζ 0 = (0,0) := by
    change E.symm (0,0) = (0,0)
    rw [← he0,E.left_inv hE]
  have hξ0 : ξ 0 = 0 := congrArg Prod.fst hζ0
  let R := (fun k : ℂ => (k,(0 : B))) ⁻¹' E.target
  have hR : IsOpen R := E.open_target.preimage (continuous_id.prodMk continuous_const)
  have hξ : ContinuousOn ξ R :=
    (E.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun k : ℂ => (k,(0 : B))) R E.target from fun _ h => h)).fst
  have hb : IsOpen (R ∩ ξ ⁻¹' (O ∩ W)) := hξ.isOpen_inter_preimage hR (hO.inter hw)
  have hb0 : (0 : ℂ) ∈ R ∩ ξ ⁻¹' (O ∩ W) := ⟨ht0,show ξ 0 ∈ O ∩ W from hξ0.symm ▸
    (show (0 : A) ∈ O ∩ W from ⟨hO0,hw0⟩)⟩
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hb 0 hb0
  let ε : NNReal := ⟨d,hd.le⟩
  let D := {k : ℂ | ‖k‖₊ < ε}
  have hball : D = Metric.ball (0 : ℂ) d := by
    ext k
    rw [Metric.mem_ball,dist_zero_right]
    exact Iff.rfl
  have hs : D ⊆ R ∩ ξ ⁻¹' (O ∩ W) := hball.symm ▸ hsub
  let V := O ∩ κ ⁻¹' D
  have hV : IsOpen V := hO.inter ((show IsOpen D by rw [hball];exact Metric.isOpen_ball).preimage κ.continuous)
  have hV0 : (0 : A) ∈ V := ⟨hO0,show κ 0 ∈ D by rw [map_zero,hball]; exact Metric.mem_ball_self hd⟩
  have hrec (a : A) (ha : a ∈ V) (hfa : F a = 0) : κ a ∈ D ∧ ξ (κ a) = a := by
    refine ⟨ha.2,?_⟩
    have hGa : E (a,0) = (κ a,0) := by
      change (κ a,F a + (0 : ℝ) • c) = (κ a,0)
      rw [hfa,zero_smul,add_zero]
    change (E.symm (κ a,0)).1 = a
    rw [← hGa,E.left_inv ha.1.2]
  have hgood (k : ℂ) (hkD : k ∈ D) : ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k := by
    have ht : (k,(0 : B)) ∈ E.target := (hs hkD).1
    have hEq : (κ (ξ k), F (ξ k) + (ζ k).2 • c) = (k,0) := E.right_inv ht
    obtain ⟨hkx,hz'⟩ := Prod.mk.inj hEq
    have ht' : (ζ k).2 = 0 := by rw [← haux (ξ k) (ζ k).2,hz',map_zero]
    rw [ht',zero_smul,add_zero] at hz'
    exact ⟨⟨(hs hkD).2.1,show κ (ξ k) ∈ D by rwa [hkx]⟩,hz',hkx⟩
  refine ⟨V,ε,ξ,hV,hV0,fun a ha => ha.1.1,show 0 < ε from hd,hξ.mono (fun _ h => (hs h).1),
    hξ0,hgood,hrec,?_⟩
  intro w hw1 k hkD
  let u : Circle := ⟨w,mem_sphere_zero_iff_norm.mpr hw1⟩
  have hwo : ρ w (ξ k) ∈ O := hW u (ξ k) (hs hkD).2.2
  have hkx := (hk w hw1 (ξ k)).trans (congrArg (fun z => w^2 * z) (hgood k hkD).2.2)
  have hwv : ρ w (ξ k) ∈ V := by
    refine ⟨hwo,show κ (ρ w (ξ k)) ∈ D from ?_⟩
    rw [hkx,hball,Metric.mem_ball,dist_zero_right,norm_mul,norm_pow,hw1,one_pow,one_mul]
    exact hkD
  have hz' := hinv w hw1 (ξ k) (hgood k hkD).1.1.1 (hgood k hkD).2.1 hwo.1
  have hh := (hrec _ hwv hz').2
  rw [hkx] at hh
  exact hh.symm

theorem the_same_positive_stabilized_coulomb_operator_supplies_its_original_weight_two_disk :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (X : Set S.Configuration),
    (∀ a ∈ X, ∀ b, S.Equivalent a b → b ∈ X) →
    let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
    let jet := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref
    ∀ (Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    (Y : Set _) = ASDLinearization.TargetSet E S.adjoint S.atlas g μ Aref Dref m →
    let π₀ := fun y : Y => (WithLp.ofLp y.val).1.ofLp 0
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m) (c : Y),
    (∀ q, ‖J q 0‖ = 1) → (∀ q, 0 < φ q) →
    c₀.val.val = (fun q => φ q • J q) →
    c.val = WithLp.toLp 2 (jet 0 (m-1) c₀, 0) →
    let j := π₀ c
    ∀ (F : Ah → Y) (L : Ah →L[ℝ] Y),
    F 0 = 0 → ContDiffAt ℝ 1 F 0 → HasFDerivAt F L 0 →
    (∀ a, (WithLp.ofLp (F a).val).1 = (WithLp.ofLp (L a).val).1) →
    (∀ (v : ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m)
      (a : Ah), a.val = jet 1 m v →
      (∫ q, φ q * inner ℝ (Read q (J q)) (π₀ (L a) q) ∂μ) = 0) →
    Module.finrank ℝ (↥Y ⧸ L.range) = 1 →
    ∀ (e : L.ker ≃L[ℝ] ℂ) (ρ : ℂ → Ah →L[ℝ] Ah) (δ : ℂ → S.Gauge),
    Continuous (fun p : Circle × Ah => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ a, ρ (w * v : Circle) a = ρ w (ρ v a)) →
    (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) →
    let Coulomb := fun a : Ah => (WithLp.ofLp (L a).val).1 = 0
    ∀ (incl : Ah → S.Configuration) (U₀ : Set Ah),
    IsOpen U₀ → (0 : Ah) ∈ U₀ →
    (∀ a ∈ U₀, F a = 0 ↔ Coulomb a ∧ incl a ∈ X) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ U₀, Coulomb a → incl a ∈ X →
      Coulomb (ρ w a) ∧ inter (δ w) (incl a) (incl (ρ w a))) →
    ∃ (Λ : Y →L[ℝ] ℝ),
      (∀ y, Λ y = inner ℝ j (π₀ y)) ∧
      (∀ y, Λ y = ∫ q, φ q * inner ℝ (Read q (J q)) (π₀ y q) ∂μ) ∧
      Λ c = (∫ q, (φ q)^2 ∂μ) ∧ 0 < Λ c ∧
      (∀ a, Λ (L a) = 0) ∧ (∀ a, Λ (F a) = 0) ∧ L.range = Λ.ker ∧
      let c₁ := (Λ c)⁻¹ • c
      Λ c₁ = 1 ∧ (∀ a (t : ℝ), Λ (F a + t • c₁) = t) ∧
      ∃ (κ : Ah →L[ℝ] ℂ),
        (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        (∃ T : (Ah × ℝ) ≃L[ℝ] (ℂ × Y),
          (∀ a t, T (a,t) = (κ a, L a + t • c₁)) ∧
          HasFDerivAt (fun p : Ah × ℝ => (κ p.1, F p.1 + p.2 • c₁))
            T.toContinuousLinearMap (0,0)) ∧
        ∃ (V : Set Ah) (ε : NNReal) (ξ : ℂ → Ah), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) := by
  classical
  intro K disk ν omega S hGeom X hsat inter G P
    μ E g m φ Dref Aref ad b Adj Read jet Ah Y hAh hY π₀ J c₀ c hJ hφ hJc hc j F L hF0 hF hDer
    hfirst hcore hcok e ρ δ hcont hcomp hcharge Coulomb incl U₀ ho hz hsol hact
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  have hcl : (Ah : Set _) = closure (Set.range (jet 1 m)) := hAh
  have hAclosed : IsClosed (Ah : Set (ASDLinearization.SourceSpace μ m)) := by rw [hcl]; exact isClosed_closure
  have hYclosed : IsClosed (Y : Set (ASDLinearization.TargetSpace μ m)) := by
    rw [hY]
    exact isClosed_closure
  letI : CompleteSpace ↥Ah := completeSpace_coe_iff_isComplete.mpr hAclosed.isComplete
  letI : CompleteSpace ↥Y := completeSpace_coe_iff_isComplete.mpr hYclosed.isComplete
  have hne : Nonempty P := by
    by_contra hn
    have heq : e.symm 1 = e.symm 0 := by
      apply Subtype.ext
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      funext i
      apply Lp.ext
      exact Eventually.of_forall fun q => (hn ⟨q⟩).elim
    exact one_ne_zero (e.symm.injective heq)
  letI : Measure.IsOpenPosMeasure μ :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  have hμ : μ ≠ 0 := by
    have hp : 0 < μ univ := isOpen_univ.measure_pos μ ⟨hne.some,mem_univ _⟩
    intro h
    rw [h] at hp
    exact (lt_irrefl (0 : ENNReal)) hp
  have hj : ∀ᵐ q ∂μ, j q = φ q • Read q (J q) := by
    have h0 : ∀ᵐ q ∂μ, j q =
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) c₀.val.val 0 q := by
      dsimp only [j,π₀]
      rw [hc]
      exact (c₀.val.property.2 (0 : Fin (m-1+1))).coeFn_toLp
    filter_upwards [h0] with q hq
    rw [hq,← map_smul]
    have hq0 : c₀.val.val q = φ q • J q := congrFun hJc q
    rw [← hq0]
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
       (CovariantSobolev.jetAt ad g Dref.val c₀.val.val 0 q
         (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
       CovariantSobolev.metricFiberCoefficient ad b q
         (c₀.val.val q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change c₀.val.val q _ = c₀.val.val q _
    exact congrArg (c₀.val.val q) (Subsingleton.elim _ _)
  have hnorm (q : P) : ‖Read q (J q)‖ ^ 2 = 1 := by
    let e₀ := CFCMetricReadout.originalMetricONB g q
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e₀ (J q)).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    have hr : ‖J q 0‖ ^ 2 = 1 := by rw [hJ,one_pow]
    refine Eq.trans ?_ hr
    exact congrArg (fun v : Fin 0 → TangentSpace (𝓡 4) (M := P) q => ‖J q v‖ ^ 2)
      (Subsingleton.elim _ _)
  have hjsq : ∀ᵐ q ∂μ, ‖j q‖ ^ 2 = (φ q)^2 := by
    filter_upwards [hj] with q hq
    rw [hq,norm_smul,mul_pow,hnorm,mul_one,Real.norm_eq_abs,sq_abs]
  have hjne : j ≠ 0 := by
    intro hh
    have hzj := Lp.eq_zero_iff_ae_eq_zero.mp hh
    letI : (ae μ).NeBot := ae_neBot.mpr hμ
    obtain ⟨q,h₁,h₂⟩ := (hjsq.and hzj).exists
    change j q = 0 at h₂
    rw [h₂,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h₁
    exact (pow_ne_zero 2 (hφ q).ne') h₁.symm
  let V₀ := fun i : Fin (m-1+1) =>
    ↥(Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ)
  let p₁ : Y →L[ℝ] ASDDomains.JetSpace μ 0 (m-1) :=
    (WithLp.fstL 2 ℝ _ _).comp Y.subtypeL
  let p₀ : Y →L[ℝ] V₀ 0 := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := V₀) 0).comp p₁
  let Λ := (innerSL ℝ j).comp p₀
  have hΛ (y : Y) : Λ y = inner ℝ j (π₀ y) := rfl
  have hphys (y : Y) : Λ y = ∫ q, φ q * inner ℝ (Read q (J q)) (π₀ y q) ∂μ := by
    rw [hΛ,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hj] with q hq
    rw [hq,real_inner_smul_left]
  have hmass : Λ c = ∫ q, (φ q)^2 ∂μ := by
    change inner ℝ j j = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hjsq] with q hq
    rw [real_inner_self_eq_norm_sq,hq]
  have hpos : 0 < Λ c := by
    change 0 < inner ℝ j j
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hjne) 2
  have hL (a : Ah) : Λ (L a) = 0 := by
    let T : Set Ah := {x | x.val ∈ Set.range (jet 1 m)}
    have hT : Set.range (jet 1 m) ⊆ (fun x : Ah => x.val) '' T := by
      intro v hv
      have hm : v ∈ Ah := by
        change v ∈ (Ah : Set (ASDLinearization.SourceSpace μ m))
        rw [hcl]
        exact subset_closure hv
      exact ⟨⟨v,hm⟩,hv,rfl⟩
    have hac : a ∈ closure T := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact closure_mono hT (show a.val ∈ closure (Set.range (jet 1 m)) by
        rw [← hcl]; exact a.property)
    have hs : T ⊆ ((Λ.comp L).ker : Set Ah) := by
      rintro x ⟨v,hv⟩
      exact (hphys (L x)).trans (hcore v x hv.symm)
    exact (closure_minimal hs (Λ.comp L).isClosed_ker) hac
  have hFL (a : Ah) : Λ (F a) = 0 := by
    have hh : π₀ (F a) = π₀ (L a) := congrArg (fun y : ASDDomains.JetSpace μ 0 (m-1) => WithLp.ofLp y 0) (hfirst a)
    rw [hΛ,hh,← hΛ,hL]
  let c₁ := (Λ c)⁻¹ • c
  have hΛc : Λ c₁ = 1 := by
    dsimp only [c₁]
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hpos.ne']
  have haux (a : Ah) (t : ℝ) : Λ (F a + t • c₁) = t := by
    rw [map_add,hFL,map_smul,hΛc,zero_add,smul_eq_mul,mul_one]
  have hr := positiveRange L Λ c₁ hΛc hL hcok
  obtain ⟨κ,hk,heq⟩ := chargeTwoCoordinate L.ker L.isClosed_ker e ρ hcont hcomp hcharge
  obtain ⟨T,hT,hDT⟩ := positiveStabilization F L Λ c₁ κ e hk hΛc hL hr hDer
  have hinv : ∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ U₀, F a = 0 → ρ w a ∈ U₀ → F (ρ w a) = 0 := by
    intro w hw a ha hfa hw0
    obtain ⟨hcA,hxA⟩ := (hsol a ha).mp hfa
    obtain ⟨hcB,hiB⟩ := hact w hw a ha hcA hxA
    exact (hsol _ hw0).mpr ⟨hcB,hsat _ hxA _ ⟨δ w,hiB⟩⟩
  exact ⟨Λ,hΛ,hphys,hmass,hpos,hL,hFL,hr,hΛc,haux,κ,hk,heq,⟨T,hT,hDT⟩,
    actualZeroDisk F Λ c₁ κ ρ hcont heq U₀ ho hz hinv hF0 hF haux T hDT⟩

end KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk
