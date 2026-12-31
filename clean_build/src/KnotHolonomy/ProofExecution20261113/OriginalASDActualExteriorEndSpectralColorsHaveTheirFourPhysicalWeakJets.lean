import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseSuppliesEachActualNativeEndTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthSpaceTimeHasItsActualAmbientFourCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthH1TimeProfilesSupplyTheSameFourProductWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsHaveRealEndJetsOnEveryTimePlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBoundaryModelsSupplyTheirActualSelfAdjointHessians
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPhysicalEndHasItsSpectralGreenIdentity

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped SchwartzMap LineDeriv

set_option maxHeartbeats 22000000

open KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Family.KnotTubularNeighborhood

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualExteriorEndSpectralColorsHaveTheirFourPhysicalWeakJets

universe u

section Internal

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

private abbrev Ambient4 := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
private abbrev ST := WithLp 2 (ℝ × Spatial)
private abbrev packST : ℝ × Spatial → ST := WithLp.toLp 2
private abbrev timeVol := (volume : Measure ℝ)
private abbrev spaceVol := (volume : Measure Spatial)
private abbrev ambientVol := (volume : Measure Ambient4)
private abbrev jointVol := timeVol.prod spaceVol
private abbrev JointLp := Lp ComplexForm 2 jointVol
private abbrev AmbientLp := Lp ComplexForm 2 ambientVol
private abbrev SpaceLp := EuclideanDerivatives.L2 Spatial ComplexForm
private abbrev ScalarColor := SU2HilbertTrace.HilbertSU2

private abbrev dir3 (i : Fin 3) : Spatial := EuclideanSpace.single i (1 : ℝ)
private abbrev dir4 (i : Fin 4) : Ambient4 := EuclideanSpace.single i (1 : ℝ)
private abbrev packDir : Fin 4 → ST :=
  Fin.cases (packST (1, 0)) (fun j => packST (0, dir3 j))

private def coordinateEquiv (E : ST ≃ₗᵢ[ℝ] Ambient4) : (ℝ × Spatial) ≃ᵐ Ambient4 :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Spatial).symm).toHomeomorph.trans E.toHomeomorph).toMeasurableEquiv

private theorem actual_coordinate_preserves_measure
    (E : ST ≃ₗᵢ[ℝ] Ambient4)
    (hRaw : MeasurePreserving (WithLp.ofLp : ST → ℝ × Spatial) volume jointVol)
    (hE : MeasurePreserving E volume ambientVol) :
    MeasurePreserving (E ∘ packST) jointVol ambientVol := by
  let c := coordinateEquiv E
  have hInv : MeasurePreserving c.symm ambientVol jointVol :=
    hRaw.comp (hE.symm E.toMeasurableEquiv)
  exact hInv.symm c.symm

private theorem real_directional_pullback
    (E : ST ≃ₗᵢ[ℝ] Ambient4) (hDir : ∀ i : Fin 4, E (packDir i) = dir4 i)
    (ψ : Ambient4 → ComplexForm) (hψ : ContDiff ℝ ∞ ψ) (z : ST) (i : Fin 4) :
    fderiv ℝ (ψ ∘ E) z (packDir i) = fderiv ℝ ψ (E z) (dir4 i) := by
  have hψ' := (hψ.differentiable (by simp) (E z)).hasFDerivAt
  have hE := E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := z)
  exact (congrArg (fun L : ST →L[ℝ] ComplexForm => L (packDir i)) (hψ'.comp z hE).fderiv).trans
    (congrArg (fderiv ℝ ψ (E z)) (hDir i))

private theorem original_inner_integrable (v : AmbientLp) (f : Ambient4 → ComplexForm)
    (hf : MemLp f 2 ambientVol) : Integrable (fun x => inner ℂ (v x) (f x)) ambientVol :=
  ((Lp.memLp v).norm.integrable_mul hf.norm).mono'
    ((Lp.aestronglyMeasurable v).inner hf.aestronglyMeasurable)
    (ae_of_all _ fun x => norm_inner_le_norm (v x) (f x))

private theorem ambient_push_read (c : (ℝ × Spatial) ≃ᵐ Ambient4)
    (hc : MeasurePreserving c jointVol ambientVol) (v : JointLp) :
    (fun p => Lp.compMeasurePreserving c.symm (hc.symm c) v (c p)) =ᵐ[jointVol] fun p => v p := by
  filter_upwards [hc.quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving v (hc.symm c))] with p hp
  exact hp.trans (congrArg v (c.symm_apply_apply p))

private theorem physical_pair_integral (c : (ℝ × Spatial) ≃ᵐ Ambient4)
    (hc : MeasurePreserving c jointVol ambientVol)
    (v : AmbientLp) (w : JointLp) (h : (fun p => v (c p)) =ᵐ[jointVol] fun p => w p)
    (ψ : Ambient4 → ComplexForm) :
    (∫ x, inner ℂ (v x) (ψ x) ∂ambientVol) =
      ∫ p, inner ℂ (w p) (ψ (c p)) ∂jointVol := by
  calc
    _ = ∫ p, inner ℂ (v (c p)) (ψ (c p)) ∂jointVol :=
      (hc.integral_comp' (fun x => inner ℂ (v x) (ψ x))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h] with p hp
      rw [hp]

private theorem profiles_to_original_ambient_jets
    (E : ST ≃ₗᵢ[ℝ] Ambient4)
    (hDir : ∀ i : Fin 4, E (packDir i) = dir4 i)
    (hPres : MeasurePreserving (E ∘ packST) jointVol ambientVol)
    (h : ℝ → SpatialH1) (ht : ℝ → SpaceLp)
    (hh : MemLp h 2 timeVol) (hHt : MemLp ht 2 timeVol)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, φ t • ht t ∂timeVol) =
        -(∫ t, deriv φ t • EuclideanDerivatives.value (h t) ∂timeVol)) :
    let coord := E ∘ packST;
    ∃ (A : AmbientLp) (D : Fin 4 → AmbientLp),
      (∀ᵐ t ∂timeVol, (fun x : Spatial => A (coord (t, x))) =ᵐ[spaceVol]
        fun x => (EuclideanDerivatives.value (h t)) x) ∧
      ∀ (ψ : Ambient4 → ComplexForm), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i : Fin 4,
        Integrable (fun x : Ambient4 => inner ℂ (D i x) (ψ x)) ambientVol ∧
        Integrable (fun x : Ambient4 => inner ℂ (A x) (fderiv ℝ ψ x (dir4 i))) ambientVol ∧
        (∫ x : Ambient4, inner ℂ (D i x) (ψ x) ∂ambientVol) =
          -(∫ x : Ambient4, inner ℂ (A x) (fderiv ℝ ψ x (dir4 i)) ∂ambientVol) := by
  intro coord
  obtain ⟨J, _, _, _, _, hJ⟩ :=
    OriginalASDArclengthH1TimeProfilesSupplyTheSameFourProductWeakJets.the_same_arclength_h1_time_values_have_all_four_product_weak_jets
  obtain ⟨hv, hd, hU, _, _, _, hProduct⟩ := hJ h ht hh hHt hWeak
  let u : JointLp := J (hv.toLp (fun t => EuclideanDerivatives.value (h t)))
  let ut : JointLp := J (hHt.toLp ht)
  let ux (j : Fin 3) : JointLp :=
    J ((hd j).toLp (fun t => EuclideanDerivatives.derivative (dir3 j) (h t)))
  let jet : Fin 4 → JointLp := Fin.cases ut ux
  let c := coordinateEquiv E
  have hc : MeasurePreserving c jointVol ambientVol := hPres
  let push (v : JointLp) : AmbientLp := Lp.compMeasurePreserving c.symm (hc.symm c) v
  let A := push u
  let D (i : Fin 4) := push (jet i)
  have hRead (v : JointLp) :
      (fun p => push v (coord p)) =ᵐ[jointVol] fun p => v p :=
    ambient_push_read c hc v
  have hValue : ∀ᵐ t ∂timeVol, (fun x : Spatial => A (coord (t, x))) =ᵐ[spaceVol]
      fun x => (EuclideanDerivatives.value (h t)) x := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hRead u), hU] with t hp hu
    filter_upwards [hp, hu] with x h1 h2
    exact h1.trans h2
  refine ⟨A, D, hValue, ?_⟩
  intro ψ hψ hψK i
  let ψp : ST → ComplexForm := ψ ∘ E
  have hψp : ContDiff ℝ ∞ ψp := hψ.comp E.toContinuousLinearEquiv.contDiff
  have hψpK : HasCompactSupport ψp := hψK.comp_homeomorph E.toHomeomorph
  have hLp : MemLp ψ 2 ambientVol := hψ.continuous.memLp_of_hasCompactSupport hψK
  have hDψ : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x (dir4 i)) :=
    (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hLp' : MemLp (fun x => fderiv ℝ ψ x (dir4 i)) 2 ambientVol :=
    hDψ.continuous.memLp_of_hasCompactSupport (hψK.fderiv_apply ℝ (dir4 i))
  refine ⟨original_inner_integrable (D i) ψ hLp,
    original_inner_integrable A (fun x => fderiv ℝ ψ x (dir4 i)) hLp', ?_⟩
  have hCore (k : Fin 4) :
      (∫ p : ℝ × Spatial, inner ℂ (jet k p) (ψp (packST p)) ∂jointVol) =
        -(∫ p : ℝ × Spatial, inner ℂ (u p) (fderiv ℝ ψp (packST p) (packDir k)) ∂jointVol) := by
    have hp := hProduct ψp hψp hψpK
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hp.2.2.2.1
    · exact hp.2.2.2.2 j
  calc
    _ = ∫ p, inner ℂ (jet i p) (ψp (packST p)) ∂jointVol :=
      physical_pair_integral c hc (D i) (jet i) (hRead (jet i)) ψ
    _ = -(∫ p, inner ℂ (u p) (fderiv ℝ ψp (packST p) (packDir i)) ∂jointVol) := hCore i
    _ = -(∫ p, inner ℂ (u p) (fderiv ℝ ψ (c p) (dir4 i)) ∂jointVol) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      exact congrArg (inner ℂ (u p)) (real_directional_pullback E hDir ψ hψ (packST p) i)
    _ = _ := congrArg Neg.neg
      (physical_pair_integral c hc A u (hRead u) (fun x => fderiv ℝ ψ x (dir4 i))).symm

set_option linter.style.haveILetI false in
private theorem projected_weak_jet
    (Q : ComplexForm →L[ℝ] ScalarColor) {μ : Measure Ambient4}
    (A D : Ambient4 → ComplexForm) (dir : Ambient4)
    (hWeak : ∀ ψ : Ambient4 → ComplexForm, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => inner ℂ (D x) (ψ x)) μ ∧
      Integrable (fun x => inner ℂ (A x) (fderiv ℝ ψ x dir)) μ ∧
      (∫ x, inner ℂ (D x) (ψ x) ∂μ) = -(∫ x, inner ℂ (A x) (fderiv ℝ ψ x dir) ∂μ))
    (ψ : Ambient4 → ScalarColor) (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ) :
    Integrable (fun x => inner ℝ (Q (D x)) (ψ x)) μ ∧
    Integrable (fun x => inner ℝ (Q (A x)) (fderiv ℝ ψ x dir)) μ ∧
    (∫ x, inner ℝ (Q (D x)) (ψ x) ∂μ) =
      -(∫ x, inner ℝ (Q (A x)) (fderiv ℝ ψ x dir) ∂μ) := by
  letI : InnerProductSpace ℝ ComplexForm := InnerProductSpace.rclikeToReal ℂ ComplexForm
  let ψc : Ambient4 → ComplexForm := Q.adjoint ∘ ψ
  have hψc : ContDiff ℝ ∞ ψc := Q.adjoint.contDiff.comp hψ
  have hψcK : HasCompactSupport ψc := hψK.comp_left Q.adjoint.map_zero
  have hDeriv (x : Ambient4) : fderiv ℝ ψc x dir = Q.adjoint (fderiv ℝ ψ x dir) :=
    congrArg (fun L : Ambient4 →L[ℝ] ComplexForm => L dir)
      (Q.adjoint.hasFDerivAt.comp x ((hψ.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hPair (z : ComplexForm) (v : ScalarColor) :
      RCLike.re (inner ℂ z (Q.adjoint v)) = inner ℝ (Q z) v :=
    Q.adjoint_inner_right z v
  obtain ⟨hLeft, hRight, hEq⟩ := hWeak ψc hψc hψcK
  let left := fun x => inner ℂ (D x) (ψc x)
  let right := fun x => inner ℂ (A x) (fderiv ℝ ψc x dir)
  have hL : (fun x => RCLike.re (left x)) = fun x => inner ℝ (Q (D x)) (ψ x) :=
    funext (fun x => hPair (D x) (ψ x))
  have hR : (fun x => RCLike.re (right x)) = fun x => inner ℝ (Q (A x)) (fderiv ℝ ψ x dir) := by
    funext x
    change RCLike.re (inner ℂ (A x) (fderiv ℝ ψc x dir)) = _
    rw [hDeriv]
    exact hPair (A x) (fderiv ℝ ψ x dir)
  refine ⟨hL ▸ hLeft.re, hR ▸ hRight.re, ?_⟩
  rw [← hL, ← hR, integral_re (show Integrable left μ from hLeft),
    integral_re (show Integrable right μ from hRight)]
  rw [hEq]
  exact Complex.neg_re _

private def projectZero : ComplexForm →L[ℝ] ScalarColor :=
  FixedCone.zeroFormInclusion.adjoint.comp SU2OneForm.realRecovery

private theorem projectZero_recover (w : ScalarColor) :
    projectZero (SU2OneForm.realEmbedding (FixedCone.zeroFormInclusion w)) = w := by
  change FixedCone.zeroFormInclusion.adjoint
    (SU2OneForm.realRecovery (SU2OneForm.realEmbedding (FixedCone.zeroFormInclusion w))) = w
  rw [SU2OneForm.realRecovery_realEmbedding]
  apply ext_inner_left ℝ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right, FixedCone.zeroFormInclusion_inner]

private theorem bounded_scalar_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hf : MemLp f 2 timeVol) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, |θ t| ≤ M) :
    MemLp (fun t => θ t • f t) 2 timeVol := by
  have hMeas := hθ.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hPoint : ∀ᵐ t ∂timeVol, ‖θ t • f t‖ ≤ ‖M • f t‖ :=
    Filter.Eventually.of_forall fun t => by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  exact (hf.const_smul M).mono hMeas hPoint

private theorem compact_test_integrable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hf : MemLp f 2 timeVol) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun t => φ t • f t) timeVol := by
  have hφLp : MemLp φ 2 timeVol := hφ.memLp_of_hasCompactSupport hc
  exact memLp_one_iff_integrable.mp (hφLp.smul hf)

private theorem temporal_cutoff_product {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u ut : ℝ → X) (hu : MemLp u 2 timeVol) (hut : MemLp ut 2 timeVol)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t : ℝ, φ t • ut t ∂timeVol) = -(∫ t : ℝ, deriv φ t • u t ∂timeVol))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ t : ℝ, φ t • (θ t • ut t + deriv θ t • u t) ∂timeVol) =
      -(∫ t : ℝ, deriv φ t • (θ t • u t) ∂timeVol) := by
  let ψ : ℝ → ℝ := fun t => φ t * θ t
  let lhs : ℝ → X := fun t => ψ t • ut t
  let rhs₁ : ℝ → X := fun t => (deriv φ t * θ t) • u t
  let rhs₂ : ℝ → X := fun t => (φ t * deriv θ t) • u t
  have hTest : ContDiff ℝ ∞ ψ := hφ.mul hθ
  have hSupport : HasCompactSupport ψ := hφc.mul_right
  have hC : Integrable lhs timeVol := compact_test_integrable hut hTest.continuous hSupport
  have h₁ : Integrable rhs₁ timeVol := compact_test_integrable hu
    ((hφ.continuous_deriv (by simp)).mul hθ.continuous) hφc.deriv.mul_right
  have h₂ : Integrable rhs₂ timeVol := compact_test_integrable hu
    (hφ.continuous.mul (hθ.continuous_deriv (by simp))) hφc.mul_right
  have hExpanded : (fun t => deriv ψ t • u t) = (fun t => rhs₁ t + rhs₂ t) := by
    funext t
    change deriv (fun s => φ s * θ s) t • u t =
      (deriv φ t * θ t) • u t + (φ t * deriv θ t) • u t
    rw [deriv_fun_mul (hφ.differentiable (by simp) t)
      (hθ.differentiable (by simp) t), add_smul]
  have h : (∫ t, lhs t ∂timeVol) = -((∫ t, rhs₁ t ∂timeVol) + (∫ t, rhs₂ t ∂timeVol)) := by
    have hh := hWeak ψ hTest hSupport
    rw [hExpanded, integral_add h₁ h₂] at hh
    exact hh
  calc
    _ = (∫ t, lhs t ∂timeVol) + (∫ t, rhs₂ t ∂timeVol) := by
      rw [← integral_add hC h₂]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        simp [lhs, rhs₂, ψ, smul_add, smul_smul]
    _ = -(∫ t, rhs₁ t ∂timeVol) := by rw [h]; abel
    _ = _ := by simp only [rhs₁, smul_smul]

private theorem temporal_identity_read {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (R : X →L[ℝ] Y) {u ut : ℝ → X} (hu : MemLp u 2 timeVol) (hut : MemLp ut 2 timeVol)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (h : (∫ t : ℝ, φ t • ut t ∂timeVol) = -(∫ t : ℝ, deriv φ t • u t ∂timeVol)) :
    (∫ t : ℝ, φ t • R (ut t) ∂timeVol) = -(∫ t : ℝ, deriv φ t • R (u t) ∂timeVol) := by
  have h1 := R.integral_comp_comm (compact_test_integrable hut hφ.continuous hφc)
  have h2 := R.integral_comp_comm
    (compact_test_integrable hu (hφ.continuous_deriv (by simp)) hφc.deriv)
  simp only [map_smul] at h1 h2
  rw [h1, h, map_neg, h2]

private theorem closed_graph_time_representative {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (graph : ClosedSubmodule ℝ (X × X))
    (hgraph : IsClosed (graph : Set (X × X)))
    (u g : ℝ → X) (hu : MemLp u 2 timeVol) (hg : MemLp g 2 timeVol)
    (h : ∀ᵐ t ∂timeVol, (u t, g t) ∈ (graph : Set (X × X))) :
    ∃ p : ℝ → graph, MemLp p 2 timeVol ∧ (∀ᵐ t ∂timeVol, (p t).val = (u t, g t)) := by
  classical
  let p (t : ℝ) : graph :=
    if ht : (u t, g t) ∈ (graph : Set (X × X)) then ⟨(u t, g t), ht⟩ else 0
  have hp : (fun t => (p t).val) =ᵐ[timeVol] fun t => (u t, g t) := by
    filter_upwards [h] with t ht
    simp only [p, dite_eq_left ht]
  have hMp : AEStronglyMeasurable p timeVol :=
    (hgraph.isClosedEmbedding_subtypeVal.isEmbedding.aestronglyMeasurable_comp_iff).mp
      ((hu.aestronglyMeasurable.prodMk hg.aestronglyMeasurable).congr hp.symm)
  have hNorm : ∀ᵐ t ∂timeVol, ‖p t‖ ≤ ‖‖u t‖ + ‖g t‖‖ := by
    filter_upwards [hp] with t ht
    change ‖(p t).val‖ ≤ ‖‖u t‖ + ‖g t‖‖
    rw [ht, Prod.norm_def, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hSum : MemLp (fun t => ‖u t‖ + ‖g t‖) 2 timeVol := hu.norm.add hg.norm
  exact ⟨p, hSum.mono hMp hNorm, hp⟩

private theorem exterior_read_zeroForm_ae
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (eta : 𝓢(Spatial, ℝ))
    (hbase : ∀ x ∈ tsupport eta,
      (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
        (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1))
    (ι : Lp ScalarColor 2 (patchedConeMeasure K nu) →ₗᵢ[ℝ] FixedCone.H K nu)
    (hι : ∀ s : Lp ScalarColor 2 (patchedConeMeasure K nu),
      (fun p : Complement K => ι s p) =ᵐ[patchedConeMeasure K nu]
        fun p => FixedCone.zeroFormInclusion (s p))
    (s : Lp ScalarColor 2 (patchedConeMeasure K nu)) :
    let affine := nativeFrozenSpatialChange K hnu.ne' z₀ p₀;
    let sc := fun p : Complement K => affine.symm (nativeSpatialCoordinates K z₀ p);
    (fun p : Complement K =>
      complexifyRealL2 (nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta (ι s)) (sc p))
      =ᵐ[patchedConeMeasure K nu]
    fun p => eta (sc p) • SU2OneForm.realEmbedding (FixedCone.zeroFormInclusion (s p)) := by
  intro affine sc
  let baseVol := patchedConeMeasure K nu
  let r_out := nativeExteriorOuterRadius K z₀ hR hRt
  let hr_out := nativeExteriorOuterRadius_pos K z₀ hR hRt
  let hr_out_le := nativeExteriorOuterRadius_le_tube K z₀ hR hRt
  let F_out := nativeExteriorForwardL2 K hnu.ne' z₀ hr_out hr_out_le
  have hQMP_sc : Measure.QuasiMeasurePreserving sc baseVol spaceVol :=
    (spatialLinear_quasiMeasurePreserving affine.symm).comp
      (nativeSpatialCoordinates_quasiMeasurePreserving K nu z₀)
  have h1 := complexifyRealL2_ae (nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta (ι s))
  have h2 := spatialRealScalarProduct_ae eta (spatialLinearPullback affine (F_out (ι s)))
  have h3 := spatialLinearPullback_ae affine (F_out (ι s))
  have h4 := nativeExteriorForwardL2_ae K hnu.ne' z₀ hr_out hr_out_le (ι s)
  filter_upwards [hQMP_sc.ae_eq_comp h1, hQMP_sc.ae_eq_comp h2, hQMP_sc.ae_eq_comp h3,
    nativeSpatialCoordinates_ae_comp K nu z₀ h4, hι s] with p hp1 hp2 hp3 hp4 hpι
  have hAffSc : affine (sc p) = nativeSpatialCoordinates K z₀ p :=
    affine.apply_symm_apply _
  change complexifyRealL2 (nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta (ι s)) (sc p) = _
  rw [show complexifyRealL2 (nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta (ι s)) (sc p) =
      SU2OneForm.realEmbedding (nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta (ι s) (sc p))
    from hp1]
  rw [show nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta (ι s) (sc p) =
      eta (sc p) • spatialLinearPullback affine (F_out (ι s)) (sc p) from hp2]
  rw [show spatialLinearPullback affine (F_out (ι s)) (sc p) = F_out (ι s) (affine (sc p))
    from hp3, hAffSc]
  rw [show F_out (ι s) (nativeSpatialCoordinates K z₀ p) =
      nativeExteriorCoordinateRepresentative K nu z₀ r_out (ι s)
        (nativeSpatialToCoordinate (nativeSpatialCoordinates K z₀ p)) from hp4]
  by_cases hη : eta (sc p) = 0
  · rw [hη, zero_smul, zero_smul, map_zero]
  · have hts : sc p ∈ tsupport eta := subset_tsupport eta hη
    have hpl : nativeExteriorOperatorPlateau K z₀ hR hRt (nativeSpatialCoordinates K z₀ p) = 1 := by
      rw [← hAffSc]
      exact (hbase (sc p) hts).eq_of_nhds
    have hpl_ts : nativeSpatialCoordinates K z₀ p ∈
        tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt) :=
      subset_tsupport _ (by
        change nativeExteriorOperatorPlateau K z₀ hR hRt (nativeSpatialCoordinates K z₀ p) ≠ 0
        rw [hpl]
        exact one_ne_zero)
    have hmem : nativeSpatialToCoordinate (nativeSpatialCoordinates K z₀ p) ∈
        nativeExteriorCoordinateSet K z₀ r_out :=
      nativeExteriorOperatorPlateau_tsupport_outer K z₀ hR hRt hpl_ts
    have hcoord : nativeSpatialToCoordinate (nativeSpatialCoordinates K z₀ p) =
        complementCoordinates K z₀ p :=
      nativeSpatialToCoordinate.apply_symm_apply _
    rw [hcoord] at hmem ⊢
    rw [nativeExteriorCoordinateRepresentative_indicator K nu z₀ hr_out hr_out_le,
      Set.indicator_of_mem hmem, complementCoordinateExtension_apply, hpι, map_smul]

end Internal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 36000000 in
set_option synthInstance.maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
theorem the_same_native_spectral_colors_have_four_weak_jets_in_the_actual_exterior_chart :
∀ (K : Representative) (n : ℕ) (hn : n ≠ 0) (z₀ : Circle)
    (conn : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K),
  let hν : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn;
  let Aref := conn.val;
  let hA := conn.property.1;
  let hreg := conn.property.2;
  let H := FixedCone.H K (n : ℝ);
  let baseVol := patchedConeMeasure K (n : ℝ);
  let Color := SU2HilbertTrace.HilbertSU2;
  let S := Lp Color 2 baseVol;
  let T := FixedCone.minimalHessian K hν z₀ Aref hA hreg;
  letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1;
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (S × S)) (ι : S →ₗᵢ[ℝ] H),
    (∀ f : S, (fun y : Complement K => ι f y) =ᵐ[baseVol]
      fun y => FixedCone.zeroFormInclusion (f y)) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
    let W := WithLp 2 (H × H);
    let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
    let pairGraph : W → W → Prop := fun x y =>
      (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
    (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
      pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
    ∀ (TB : V →ₗ.[ℂ] V),
      (∀ x y : V, (x,y) ∈ TB.graph ↔
        ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let LW := Lp (α := ℝ) W 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (T₀ : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T₀ f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      ∃ Tt Ttt Tw Ttw Tww : L →L[ℂ] L,
        ‖Tt‖ ≤ 1 ∧ ‖Ttt‖ ≤ 1 ∧ ‖Tw‖ ≤ 1 ∧ ‖Ttw‖ ≤ 1 ∧ ‖Tww‖ ≤ 1 ∧
        (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
          fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
          fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Tw f) a) =ᵐ[ScalarModeMeasure]
          fun a => ((ang a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Ttw f) a) =ᵐ[ScalarModeMeasure]
          fun a => (Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
          fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) ∧
        (∀ f : L, ∀ (j : ℕ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          let I := fun (g : L) (ψ : ℝ → ℝ) =>
            ∫ t : ℝ, b.repr (g t) j * (ψ t : ℂ) ∂dt;
          I (Tt f) φ = -I (T₀ f) (deriv φ) ∧
          I (Ttt f) φ = -I (Tt f) (deriv φ) ∧
          I (Ttw f) φ = -I (Tw f) (deriv φ)) ∧
        (∀ (δ : ℝ) (B : L →L[ℂ] L),
          (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
            fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
          let κ := normalShift δ e;
          B = Tww - Ttt - ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T₀) ∧
        ∃ (A At : L →L[ℝ] LW),
          ‖A‖ ≤ 1 ∧ ‖At‖ ≤ 1 ∧
          (∀ f : L, ∀ᵐ t ∂dt,
            pairGraph (includePair (T₀ f t)) (A f t) ∧
            pairGraph (A f t) (includePair (Tww f t)) ∧
            pairGraph (includePair (Tt f t)) (At f t) ∧
            ‖A f t‖ = ‖Tw f t‖ ∧ ‖At f t‖ = ‖Ttw f t‖) ∧
          (∀ (f : L) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            (∫ t : ℝ, φ t • At f t ∂dt) = -(∫ t : ℝ, deriv φ t • A f t ∂dt)) ∧
          ∃ (Inc : V →L[ℝ] W) (Pick : Bool → W →L[ℝ] H),
            (∀ v : V, Inc v = includePair v) ∧
            (∀ x : W, Pick false x = x.fst ∧ Pick true x = x.snd) ∧
            ‖Inc‖ ≤ 1 ∧ (∀ j, ‖Pick j‖ ≤ 1) ∧
            ∀ (R : ℝ) (hR : 0 < R) (hRt : R ≤ tubeRadius K)
              (p₀ : Complement K), p₀ ∉ complementTubeBall K R →
              let Zst := WithLp 2 (ℝ × Spatial);
              let Y := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4;
              let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let dy := (volume : Measure Spatial);
              let dv := (volume : Measure Y);
              let affine := nativeFrozenSpatialChange K hν.ne' z₀ p₀;
              let sc := fun p : Complement K => affine.symm (nativeSpatialCoordinates K z₀ p);
              let Graph := NativeGraphDomain K hν z₀ Aref hA hreg;
              ∃ (chi eta : 𝓢(Spatial,ℝ)) (G : Graph →L[ℝ] SpatialH1)
                (E : Zst ≃ₗᵢ[ℝ] Y),
                let coord := fun z : ℝ × Spatial => E (WithLp.toLp 2 z);
                HasCompactSupport (chi : Spatial → ℝ) ∧
                HasCompactSupport (eta : Spatial → ℝ) ∧
                (eta : Spatial → ℝ) =ᶠ[𝓝 (sc p₀)] (fun _ => 1) ∧
                (∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1)) ∧
                (∀ x ∈ tsupport eta,
                  (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt (affine y)) =ᶠ[𝓝 x]
                    (fun _ => 1)) ∧
                principalSize (fun j => (complexifiedSchwartzCoefficient
                  (nativeExteriorLocalizedPrincipal K hν.ne' z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction) < 1 ∧
                (∀ p : Graph, EuclideanDerivatives.value (G p) =
                  complexifyRealL2 (nativeExteriorGraphValue K hν z₀ hR hRt Aref hA hreg p₀ eta p)) ∧
                (∀ (t : ℝ) (x : Spatial), (coord (t,x)).ofLp 0 = t ∧
                  ∀ j : Fin 3, (coord (t,x)).ofLp j.succ = x.ofLp j) ∧
                MeasurePreserving coord (dt.prod dy) dv ∧
                ∀ (f : L) (j : Bool),
                  let Cj := (Pick j).comp Inc;
                  let u := fun t : ℝ => Cj (T₀ f t);
                  let ut := fun t : ℝ => Cj (Tt f t);
                  let utt := fun t : ℝ => Cj (Ttt f t);
                  let g := fun t : ℝ => Pick j (A f t);
                  let gt := fun t : ℝ => Pick j (At f t);
                  let g2 := fun t : ℝ => Cj (Tww f t);
                  MemLp u 2 dt ∧ MemLp ut 2 dt ∧ MemLp utt 2 dt ∧
                  MemLp g 2 dt ∧ MemLp gt 2 dt ∧ MemLp g2 2 dt ∧
                  (∀ᵐ t ∂dt, (u t,g t) ∈ T.graph ∧ (ut t,gt t) ∈ T.graph ∧
                    (g t,g2 t) ∈ T.graph) ∧
                  (∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                    (∫ t : ℝ, φ t • ut t ∂dt) = -(∫ t : ℝ, deriv φ t • u t ∂dt) ∧
                    (∫ t : ℝ, φ t • utt t ∂dt) = -(∫ t : ℝ, deriv φ t • ut t ∂dt) ∧
                    (∫ t : ℝ, φ t • gt t ∂dt) = -(∫ t : ℝ, deriv φ t • g t ∂dt)
    ) ∧
                  ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ →
                    (∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ t, |θ t| ≤ Cθ ∧ |deriv θ t| ≤ Cθ) →
                    ∃ (v : Y → Color) (dvj : Fin 4 → Y → Color),
                      MemLp v 2 dv ∧ (∀ i, MemLp (dvj i) 2 dv) ∧
                      (∀ᵐ t ∂dt, ∀ᵐ p ∂baseVol,
                        v (coord (t,sc p)) = (θ t * eta (sc p)) •
                          ((if j then (C (T₀ f t)).snd else (C (T₀ f t)).fst) p)) ∧
                      ∀ (ψ : Y → Color), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                        ∀ i : Fin 4,
                          Integrable (fun x : Y => inner ℝ (dvj i x) (ψ x)) dv ∧
                          Integrable (fun x : Y => inner ℝ (v x) (fderiv ℝ ψ x (d i))) dv ∧
                          (∫ x : Y, inner ℝ (dvj i x) (ψ x) ∂dv) =
                            -(∫ x : Y, inner ℝ (v x) (fderiv ℝ ψ x (d i)) ∂dv) := by
  intro K n hn z₀ conn hν Aref hA hreg H baseVol Color S T
    V _ _ _ b freq e C ι hι hNonneg hI W includePair pairGraph hMode TB hTB
    dt L LW F q τ ang T₀ hT₀
  letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1
  have hClosed : IsClosed (T.graph : Set (H × H)) :=
    FixedCone.minimalHessian_isClosed K hν z₀ Aref hA hreg
  have hSym (x a y z : H) (hx : (x, a) ∈ T.graph) (hy : (y, z) ∈ T.graph) :
      inner ℝ a y = inner ℝ x z := by
    have hx' : (x, a) ∈ closedCompactHessianGraph K hν z₀ Aref hA hreg := by
      rw [← minimalHessian_graph K hν z₀ Aref hA hreg]
      exact hx
    have hy' : (y, z) ∈ closedCompactHessianGraph K hν z₀ Aref hA hreg := by
      rw [← minimalHessian_graph K hν z₀ Aref hA hreg]
      exact hy
    exact closedCompactHessianGraph_green K hν z₀ Aref hA hreg hx' hy'
  obtain ⟨Tt, Ttt, Tw, Ttw, Tww, hTtNorm, hTttNorm, hTwNorm, hTtwNorm, hTwwNorm,
    hTt, hTtt, hTw, hTtw, hTww, hModalWeak, hSymbol,
    A, At, hANorm, hAtNorm, hPair, hAngularWeak,
    Inc, Pick, hInc, hPick, hIncNorm, hPickNorm, hColor⟩ :=
    OriginalASDNormalInverseSuppliesEachActualNativeEndTimeProfile.the_same_normal_inverse_supplies_the_actual_two_native_time_profile_pairs.{u, 0, 0}
      V S H b freq e C ι T hNonneg hI hClosed hSym hMode TB hTB T₀ hT₀
  refine ⟨Tt, Ttt, Tw, Ttw, Tww, hTtNorm, hTttNorm, hTwNorm, hTtwNorm, hTwwNorm,
    hTt, hTtt, hTw, hTtw, hTww, hModalWeak, hSymbol,
    A, At, hANorm, hAtNorm, hPair, hAngularWeak,
    Inc, Pick, hInc, hPick, hIncNorm, hPickNorm, ?_⟩
  intro R hR hRt p₀ hp₀ Zst Y d dy dv affine sc Graph
  obtain ⟨chi, eta, hchiCompact, hetaCompact, hetaGerm, _, hchiOne, hbase, hsmall⟩ :=
    nativeExterior_small_principal_nested_cutoffs_exists K hν.ne' z₀ hR hRt p₀ hp₀
  let G : Graph →L[ℝ] SpatialH1 :=
    nativeExteriorLocalH1 K hν z₀ hR hRt Aref hA hreg p₀ chi eta hchiOne hbase hsmall
  have hGVal (p : Graph) : EuclideanDerivatives.value (G p) =
      complexifyRealL2 (nativeExteriorGraphValue K hν z₀ hR hRt Aref hA hreg p₀ eta p) :=
    congrArg (fun M : Graph →L[ℝ] SpatialL2 => M p)
      (nativeExteriorLocalH1_value K hν z₀ hR hRt Aref hA hreg p₀ chi eta hchiOne hbase hsmall)
  obtain ⟨hRaw, E, hCoor, hDir, _, hE, _, _⟩ :=
    OriginalASDArclengthSpaceTimeHasItsActualAmbientFourCoordinates.the_actual_arclength_time_product_is_the_same_ambient_weak_jet_chart.{0}
  have hPres : MeasurePreserving (E ∘ packST) (dt.prod dy) dv :=
    actual_coordinate_preserves_measure E hRaw hE
  refine ⟨chi, eta, G, E, hchiCompact, hetaCompact, hetaGerm, hchiOne, hbase, hsmall,
    hGVal, (fun t x => hCoor (packST (t, x))), hPres, ?_⟩
  let coord : ℝ × Spatial → Y := fun z => E (WithLp.toLp 2 z)
  let Read : H →L[ℝ] SpatialL2 :=
    complexifyRealL2.comp (nativeExteriorLocalizedValue K hν z₀ hR hRt p₀ eta)
  have hGRead (p : Graph) : EuclideanDerivatives.value (G p) = Read p.val.1 :=
    hGVal p
  have hQMP_sc : Measure.QuasiMeasurePreserving sc baseVol dy :=
    (spatialLinear_quasiMeasurePreserving affine.symm).comp
      (nativeSpatialCoordinates_quasiMeasurePreserving K (n : ℝ) z₀)
  intro f j Cj u ut utt g gt g2
  obtain ⟨hu, hut, hutt, hg, hgt, hg2, hMin, hWeak⟩ := hColor f j
  refine ⟨hu, hut, hutt, hg, hgt, hg2, hMin, hWeak, ?_⟩
  intro θ hθ hθBounds
  obtain ⟨Cθ, hCθ0, hCθ⟩ := hθBounds
  have hUG : ∀ᵐ t ∂dt, (u t, g t) ∈ (Graph : Set (H × H)) := by
    filter_upwards [hMin] with t ht
    exact ht.1
  obtain ⟨p, hp, hpVal⟩ := closed_graph_time_representative Graph hClosed u g hu hg hUG
  let h₀ : ℝ → SpatialH1 := fun t => G (p t)
  have hh₀ : MemLp h₀ 2 dt := G.comp_memLp' hp
  let h : ℝ → SpatialH1 := fun t => θ t • h₀ t
  have hh : MemLp h 2 dt :=
    bounded_scalar_mul hh₀ hθ.continuous Cθ hCθ0 (fun t => (hCθ t).1)
  let uCut : ℝ → H := fun t => θ t • u t
  have huCut : MemLp uCut 2 dt :=
    bounded_scalar_mul hu hθ.continuous Cθ hCθ0 (fun t => (hCθ t).1)
  let derivativeCut : ℝ → H := fun t => θ t • ut t + deriv θ t • u t
  have hDerivativeCut : MemLp derivativeCut 2 dt :=
    (bounded_scalar_mul hut hθ.continuous Cθ hCθ0 (fun t => (hCθ t).1)).add
      (bounded_scalar_mul hu (hθ.continuous_deriv (by simp)) Cθ hCθ0 (fun t => (hCθ t).2))
  let ht : ℝ → SpatialL2 := fun t => Read (derivativeCut t)
  have hHt : MemLp ht 2 dt := Read.comp_memLp' hDerivativeCut
  have hValueSmul (r : ℝ) (x : SpatialH1) :
      EuclideanDerivatives.value (r • x) = r • EuclideanDerivatives.value x :=
    (EuclideanDerivatives.value.restrictScalars ℝ).map_smul r x
  have hValEq : ∀ᵐ t ∂dt, EuclideanDerivatives.value (h t) = θ t • Read (u t) := by
    filter_upwards [hpVal] with t hpt
    change EuclideanDerivatives.value (θ t • G (p t)) = θ t • Read (u t)
    rw [hValueSmul, hGRead, hpt]
  have hTimeWeak (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      (∫ t : ℝ, φ t • ht t ∂dt) =
        -(∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt) := by
    have hProd : (∫ t : ℝ, φ t • derivativeCut t ∂dt) =
        -(∫ t : ℝ, deriv φ t • uCut t ∂dt) :=
      temporal_cutoff_product u ut hu hut (fun ψ hψ hc => (hWeak ψ hψ hc).1) θ hθ φ hφ hφc
    have hReadProd := temporal_identity_read Read huCut hDerivativeCut φ hφ hφc hProd
    have hInt : (∫ t : ℝ, deriv φ t • Read (uCut t) ∂dt) =
        ∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt := by
      apply integral_congr_ae
      filter_upwards [hValEq] with t he
      change deriv φ t • Read (θ t • u t) = deriv φ t • EuclideanDerivatives.value (h t)
      rw [map_smul, he]
    rw [hInt] at hReadProd
    exact hReadProd
  obtain ⟨Acplx, Dcplx, hAread, hCplxWeak⟩ :=
    profiles_to_original_ambient_jets E hDir hPres h ht hh hHt hTimeWeak
  let v : Y → Color := fun x => projectZero (Acplx x)
  let dvj : Fin 4 → Y → Color := fun i x => projectZero (Dcplx i x)
  refine ⟨v, dvj, projectZero.comp_memLp Acplx, fun i => projectZero.comp_memLp (Dcplx i), ?_, ?_⟩
  · let fj (t : ℝ) : S := if j then (C (T₀ f t)).snd else (C (T₀ f t)).fst
    have huValue (t : ℝ) : u t = ι (fj t) := by
      change Pick j (Inc (T₀ f t)) = ι (fj t)
      rw [hInc]
      cases j
      · exact (hPick (includePair (T₀ f t))).1
      · exact (hPick (includePair (T₀ f t))).2
    filter_upwards [hAread, hValEq] with t hAt hht
    have hAt' : (fun x : Spatial => Acplx (coord (t, x))) =ᵐ[dy]
        fun x => (θ t • Read (ι (fj t))) x := by
      rw [← huValue t, ← hht]
      exact hAt
    have hScaled : (fun x : Spatial => (θ t • Read (ι (fj t))) x) =ᵐ[dy]
        fun x => θ t • Read (ι (fj t)) x :=
      Lp.coeFn_smul (θ t) (Read (ι (fj t)))
    have hExtRead :=
      exterior_read_zeroForm_ae K hν z₀ hR hRt p₀ eta hbase ι hι (fj t)
    filter_upwards [hQMP_sc.ae_eq_comp hAt', hQMP_sc.ae_eq_comp hScaled, hExtRead]
      with p hpA hpScale hpExt
    change projectZero (Acplx (coord (t, sc p))) = (θ t * eta (sc p)) • fj t p
    have hpA' : Acplx (coord (t, sc p)) = (θ t • Read (ι (fj t))) (sc p) := hpA
    have hpScale' : (θ t • Read (ι (fj t))) (sc p) = θ t • Read (ι (fj t)) (sc p) := hpScale
    have hpExt' : Read (ι (fj t)) (sc p) =
        eta (sc p) • SU2OneForm.realEmbedding (FixedCone.zeroFormInclusion (fj t p)) := hpExt
    rw [hpA', hpScale', hpExt', map_smul, map_smul, projectZero_recover, smul_smul]
  · intro ψ hψ hψK i
    exact projected_weak_jet projectZero Acplx (Dcplx i) (d i)
      (fun test hTest hComp => hCplxWeak test hTest hComp i) ψ hψ hψK

end KnotHolonomy.ProofExecution20261113.OriginalASDActualExteriorEndSpectralColorsHaveTheirFourPhysicalWeakJets
