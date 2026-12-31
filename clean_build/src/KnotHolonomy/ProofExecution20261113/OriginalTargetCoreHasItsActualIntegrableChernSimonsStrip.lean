import KnotHolonomy.FullContracts20261013.FloerGeometricContracts
import KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic
import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureLinearization
import KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverExtension
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertBracket
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.ConeFrameVolumeBasis
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeBochner
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration SingularAnalysis
open SingularAnalysis.FixedCone SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs BirthOriginalCompactPhysicalCore BirthOriginalPhysicalClosedness

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

abbrev TargetCore (s : TargetSetup) :=
  Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order

def ramp (t : ℝ) : ℝ := (t + 1) / 2

private def originalSU2OneForm {K : Representative}
    (a : ConeSmoothOneForm K HilbertSU2) :
    ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun q : Complement K => TangentSpace (𝓡 3) q →L[ℝ] su2) := by
  refine ⟨fun p => toActual.toContinuousLinearMap.comp (a p), ?_⟩
  apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
  have ha : ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff a z)).2
  exact toActual.contDiff.comp_contMDiff ha

private theorem physical_originalSU2OneForm {K : Representative}
    (a : ConeSmoothOneForm K HilbertSU2) :
    (originalPhysicalExtended K (originalSU2OneForm a)).2 = a := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  apply toActual.injective
  exact (originalPhysicalExtended_apply K (originalSU2OneForm a) p v).2

def actualHilbertExterior {K : Representative} (A : SmoothConnection K)
    (a : ConeSmoothOneForm K HilbertSU2)
    (p : Complement K) : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2 :=
  nativeSmoothD1 (BoundaryOrbifoldSobolev.normConnection K A.val A.property.1) a p

def actualHilbertBracket {K : Representative} (a : ConeSmoothOneForm K HilbertSU2)
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) : HilbertSU2 :=
  adjoint (toActual (a p u)) (a p w)

theorem target_reference_is_flat (s : TargetSetup) (p : Complement s.x.representative) :
    complementCurvature s.x.representative (targetReference s.x).val p = 0 := by
  exact targetReferenceForm_flat s.x.m s.x.hm (targetResidue s.x).val p

private theorem matrixOneForm_smul_actual {K : Representative} (t : ℝ)
    (a : ConeSmoothOneForm K HilbertSU2) :
    matrixOneForm (t • a) = t • matrixOneForm a := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  change toMatrix (t • a p v) = t • toMatrix (a p v)
  exact map_smul toMatrix t (a p v)

private theorem originalMatrixForm_eq_native {K : Representative}
    (a : ConeSmoothOneForm K HilbertSU2) :
    su2FormToMatrix (𝓡 3) (originalSU2OneForm a) = matrixOneForm a := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem originalD1_eq_actual_matrix {K : Representative} (A : SmoothConnection K)
    (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A.val A.property.1)
      (originalSU2OneForm a) p u w : Matrix2) = toMatrix (actualHilbertExterior A a p u w) := by
  have h := originalPhysicalExtended_D1 K A.val A.property.1 (originalSU2OneForm a) p u w
  rw [physical_originalSU2OneForm] at h
  change actualHilbertExterior A a p u w = _ at h
  rw [h, toMatrix_symm]

/-- Both coefficients of the original flat target curvature are actual native
objects. The quadratic coefficient contains one commutator, not two. -/
theorem target_affine_native_curvature_reads_actual_two_rows :
    ∀ (s : TargetSetup) (a : TargetCore s) (t : ℝ) (p : Complement s.x.representative)
      (u w : TangentSpace (𝓡 3) p),
    complementCurvature s.x.representative
      ((affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order a) t).form p u w =
      ramp t • toMatrix (actualHilbertExterior (targetReference s.x) a.val p u w) +
        (ramp t)^2 • toMatrix (actualHilbertBracket a.val p u w) := by
  intro s a t p u w
  let K := s.x.representative
  let A := targetReference s.x
  have hB :
      ((affineNativeFamily K s.degree s.exponent s.degree_ne_zero A s.order a) t).form =
        A.val + ramp t • su2FormToMatrix (𝓡 3) (originalSU2OneForm a.val) := by
    change (fun q => A.val q + matrixOneForm (ramp t • a.val) q) = _
    rw [matrixOneForm_smul_actual, originalMatrixForm_eq_native] <;> rfl
  rw [hB, complementCurvature_affine_expansion K A.val A.property.1 A.property.2
    (originalSU2OneForm a.val) (ramp t) p u w]
  rw [show complementCurvature K A.val p = 0 from target_reference_is_flat s p]
  rw [originalD1_eq_actual_matrix]
  simp only [ContinuousLinearMap.zero_apply, zero_add, actualHilbertBracket, toMatrix_adjoint] <;> rfl

/-- The actual temporal coefficient is independent of the affine time and
uses exactly the inherited half of the original one-form. -/
theorem target_affine_native_time_slot_exact (s : TargetSetup) (a : TargetCore s)
    (t : ℝ) (p : Complement s.x.representative) (i : Fin 3) :
    HonestLift.temporalCurvatureCoefficient (1 : Circle)
      (affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order a) t p i =
      (1 / 2 : ℝ) • matrixOneForm a.val p
        (complementCoordinateFrame s.x.representative (1 : Circle) p (Pi.single i 1)) := by
  exact KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic.original_actual_time_slot_exact
    s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order
    a (1 : Circle) t p i

#print axioms target_reference_is_flat
#print axioms target_affine_native_curvature_reads_actual_two_rows
#print axioms target_affine_native_time_slot_exact

example :
∀ (s : TargetSetup)
  (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order)
  (τ : ℝ) (p : Complement s.x.representative)
  (v w : TangentSpace (𝓡 3) p),
  complementCurvature s.x.representative
    ((affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order a) τ).form p v w =
    ramp τ • toMatrix (actualHilbertExterior (targetReference s.x) a.val p v w) +
      (ramp τ)^2 • toMatrix (actualHilbertBracket a.val p v w) :=
  target_affine_native_curvature_reads_actual_two_rows

example :
∀ (s : TargetSetup)
  (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order)
  (τ : ℝ) (q : Complement s.x.representative) (j : Fin 3),
  HonestLift.temporalCurvatureCoefficient (1 : Circle)
    (affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order a) τ q j =
    (1 / 2 : ℝ) • matrixOneForm a.val q
      (complementCoordinateFrame s.x.representative (1 : Circle) q (Pi.single j 1)) :=
  target_affine_native_time_slot_exact

example :
∀ (s : TargetSetup) (q : Complement s.x.representative),
  complementCurvature s.x.representative (targetReference s.x).val q = 0 :=
  target_reference_is_flat


namespace FirstOrderCoverage
open KnotHolonomy.ProofExecution20261113
open CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

def targetConeFrame (s : TargetSetup) (p : Complement s.x.representative) (i : Fin 3) :
    TangentSpace (𝓡 3) p :=
  patchedConeFrame s.x.representative (s.degree : ℝ) (1 : Circle) p i

def actualFirstConeComponent (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) (i j : Fin 3) : HilbertSU2 :=
  nativeComponent s.x.representative s.degree s.degree_ne_zero
    (targetReference s.x) a.val 1 ![i,j] p

private theorem actual_first_cone_component_formula (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) (i j : Fin 3) :
    let K := s.x.representative
    let A := targetReference s.x
    let g := BoundaryConeMetric.metric K (s.degree : ℝ) s.degree_ne_zero
    let cov := BoundaryOrbifoldSobolev.normConnection K A.val A.property.1
    let e := targetConeFrame s
    actualFirstConeComponent s a p i j =
      cov (fun q => a.val q (e q j)) p (e p i) -
        a.val p (leviCivitaFormula g (fun q => e q j) (fun q => e q i) p) := by
  dsimp only
  let K := s.x.representative
  let A := targetReference s.x
  let g := BoundaryConeMetric.metric K (s.degree : ℝ) s.degree_ne_zero
  let cov := BoundaryOrbifoldSobolev.normConnection K A.val A.property.1
  let e := targetConeFrame s
  let W := BoundaryOrbifoldSobolev.oneAsExtended K a.val
  let T := BoundaryOrbifoldSobolev.oneTensor K a.val
  let X : Fin 2 → VectorField (n := 3) (M := Complement K) :=
    ![fun q => e q i, fun q => e q j]
  have hT : SmoothTensor HilbertSU2 T :=
    SourceSmoothTensorAdmission.oneTensor_smooth K W
  have hX (k : Fin 2) :
      ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
        (fun q => (⟨q, X k q⟩ : TangentBundle (𝓡 3) (Complement K))) p := by
    fin_cases k
    · exact (patchedConeFrame_contMDiff K s.degree_ne_zero (1 : Circle) i).contMDiffAt
    · exact (patchedConeFrame_contMDiff K s.degree_ne_zero (1 : Circle) j).contMDiffAt
  have hV := congrFun
    (oneJetTensor_full_value K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1 p)
    (fun k => X k p)
  have hFT := congrFun (firstTensor_full_value HilbertSU2 g cov T hT p) (fun k => X k p)
  have hp :
      actualFirstConeComponent s a p i j =
        oneJetTensor K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1 p
          (fun k => X k p) := by
    unfold actualFirstConeComponent nativeComponent
    rw [show ((NativeTensorComponents.component K (s.degree : ℝ) s.degree_ne_zero
      (oneJetTensor K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1)
      (oneJetTensor_smooth K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1)
      (![i,j] : Fin 2 → Fin 3)) p : HilbertSU2) =
        oneJetTensor K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1 p
          (fun k => patchedConeFrame K (s.degree : ℝ) (1 : Circle) p ((![i,j] : Fin 2 → Fin 3) k)) from
      congrFun (NativeTensorComponents.component_full_value K (s.degree : ℝ) s.degree_ne_zero
        (oneJetTensor K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1)
        (oneJetTensor_smooth K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1)
        (![i,j] : Fin 2 → Fin 3)) p]
    apply congrArg (oneJetTensor K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1 p)
    funext k
    fin_cases k <;> rfl
  have hv' :
      oneJetTensor K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1 p
        (fun k => X k p) =
      jetAt HilbertSU2 g cov T 1 p (fun k => X k p) := hV
  calc
    actualFirstConeComponent s a p i j =
        oneJetTensor K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 1 p
          (fun k => X k p) := hp
    _ = jetAt HilbertSU2 g cov T 1 p (fun k => X k p) := hv'
    _ = firstTensor HilbertSU2 g cov T hT p (fun k => X k p) := hFT.symm
    _ = covariantStep HilbertSU2 g cov 1 (fun Y q => T q (fun k => Y k q)) X p :=
      (covariantStep_eq_firstTensor HilbertSU2 g cov T hT p X hX).symm
    _ = _ := by
      simp only [covariantStep, Fin.sum_univ_one, Function.update_self] <;> rfl

/-- The original Hilbert covariant exterior derivative is exactly the
antisymmetrized first physical tensor on the same native sphere basis. -/
theorem actual_target_D1_is_antisymmetrized_first_cone_jet
    (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) (i j : Fin 3) :
    actualHilbertExterior (targetReference s.x) a.val p (targetConeFrame s p i) (targetConeFrame s p j) =
      actualFirstConeComponent s a p i j - actualFirstConeComponent s a p j i := by
  let K := s.x.representative
  let A := targetReference s.x
  let g := BoundaryConeMetric.metric K (s.degree : ℝ) s.degree_ne_zero
  let cov := BoundaryOrbifoldSobolev.normConnection K A.val A.property.1
  let X := fun q => targetConeFrame s q i
  let Y := fun q => targetConeFrame s q j
  have hX : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement K))) p :=
    (patchedConeFrame_contMDiff K s.degree_ne_zero (1 : Circle) i).contMDiffAt.mdifferentiableAt (by simp)
  have hY : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 3) (Complement K))) p :=
    (patchedConeFrame_contMDiff K s.degree_ne_zero (1 : Circle) j).contMDiffAt.mdifferentiableAt (by simp)
  have ht := LeviCivitaKoszul.torsion_free g p X Y hX hY
  change nativeSmoothD1 cov a.val p (X p) (Y p) = _
  rw [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply _ _ _ hX hY]
  rw [actual_first_cone_component_formula, actual_first_cone_component_formula]
  change cov (fun q => a.val q (Y q)) p (X p) -
      cov (fun q => a.val q (X q)) p (Y p) -
        a.val p (_root_.VectorField.mlieBracket (𝓡 3) X Y p) =
      (cov (fun q => a.val q (Y q)) p (X p) - a.val p (leviCivitaFormula g Y X p)) -
        (cov (fun q => a.val q (X q)) p (Y p) - a.val p (leviCivitaFormula g X Y p))
  rw [← ht, map_sub]
  abel

theorem actual_target_first_jet_is_physical_L2 (s : TargetSetup) (a : TargetCore s) :
    MemLp (BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
      (targetReference s.x).val (targetReference s.x).property.1 a.val 1) 2
      (patchedConeMeasure s.x.representative (s.degree : ℝ)) := by
  let i : Fin s.order := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) s.order_large⟩
  exact a.property.2 i

theorem actual_target_core_rows_have_one_global_bound (s : TargetSetup) (a : TargetCore s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : Complement s.x.representative) (i : Fin 3),
      ‖a.val p (targetConeFrame s p i)‖ ≤ B := by
  let K := s.x.representative
  let W := BoundaryOrbifoldSobolev.oneAsExtended K a.val
  obtain ⟨B,hB,hW⟩ := regularCoverSmooth_global_bound K (Nat.ne_of_gt s.degree_pos)
    s.exponent (1 : Circle) W a.property.1
  refine ⟨B,hB,?_⟩
  intro p i
  let b := fieldCoordinates K (s.degree : ℝ) (1 : Circle) (smoothNativeField K W) p
  have eqv : b i.succ = a.val p (targetConeFrame s p i) := by
    fin_cases i <;> rfl
  rw [← eqv]
  exact (PiLp.norm_apply_le b i.succ).trans (hW p)

theorem actual_target_first_cone_component_bound (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) (i j : Fin 3) :
    ‖actualFirstConeComponent s a p i j‖ ≤
      ‖BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
        (targetReference s.x).val (targetReference s.x).property.1 a.val 1 p‖ :=
  actual_component_le_full_jet s.x.representative s.degree s.degree_ne_zero
    (targetReference s.x) a.val 1 ![i,j] p

#print axioms actual_target_D1_is_antisymmetrized_first_cone_jet
#print axioms actual_target_first_jet_is_physical_L2
#print axioms actual_target_core_rows_have_one_global_bound
#print axioms actual_target_first_cone_component_bound

example :
∀ (s : TargetSetup) (a : TargetCore s) (p : Complement s.x.representative) (i j : Fin 3),
  nativeSmoothD1 (BoundaryOrbifoldSobolev.normConnection s.x.representative
    (targetReference s.x).val (targetReference s.x).property.1)
    a.val p (targetConeFrame s p i) (targetConeFrame s p j) =
      actualFirstConeComponent s a p i j - actualFirstConeComponent s a p j i :=
  actual_target_D1_is_antisymmetrized_first_cone_jet

example :
∀ (s : TargetSetup) (a : TargetCore s),
  MemLp (BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
    (targetReference s.x).val (targetReference s.x).property.1 a.val 1) 2
    (patchedConeMeasure s.x.representative (s.degree : ℝ)) :=
  actual_target_first_jet_is_physical_L2

example :
∀ (s : TargetSetup) (a : TargetCore s),
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Complement s.x.representative) (j : Fin 3),
    ‖a.val q (targetConeFrame s q j)‖ ≤ C :=
  actual_target_core_rows_have_one_global_bound

example :
∀ (s : TargetSetup) (a : TargetCore s) (p : Complement s.x.representative) (i j : Fin 3),
  ‖actualFirstConeComponent s a p i j‖ ≤
    ‖BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
      (targetReference s.x).val (targetReference s.x).property.1 a.val 1 p‖ :=
  actual_target_first_cone_component_bound

end FirstOrderCoverage


open FirstOrderCoverage
open ChernSimonsFunctional
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

private def signedTracePair (x y : HilbertSU2) : ℝ := (-2 : ℝ) * ⟪x,y⟫_ℝ

private theorem signedTracePair_eq_actual_trace (x y : HilbertSU2) :
    signedTracePair x y = (Matrix.trace (toMatrix x * toMatrix y)).re := by
  have h := inner_eq_neg_half_trace x y
  unfold signedTracePair
  linarith

private def signedTraceLinear : HilbertSU2 →ₗ[ℝ] HilbertSU2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ signedTracePair
    (by intro x y v; simp only [signedTracePair, inner_add_left]; ring)
    (by intro t x v; simp only [signedTracePair, real_inner_smul_left, smul_eq_mul]; ring)
    (by intro x u v; simp only [signedTracePair, inner_add_right]; ring)
    (by intro t x v; simp only [signedTracePair, real_inner_smul_right, smul_eq_mul]; ring)

private def hilbertBracketLinear : HilbertSU2 →ₗ[ℝ] HilbertSU2 →ₗ[ℝ] HilbertSU2 :=
  LinearMap.mk₂ ℝ (fun p q => adjoint (toActual p) q)
    (by
      intro p q v
      apply toActual.injective
      simp only [map_add, adjoint_apply, toActual.apply_symm_apply, add_lie])
    (by
      intro t p v
      apply toActual.injective
      simp only [map_smul, adjoint_apply, toActual.apply_symm_apply, smul_lie])
    (by intro u x y; exact map_add (adjoint (toActual u)) x y)
    (by intro t u x; exact map_smul (adjoint (toActual u)) t x)

private def targetD1Linear (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) :
    TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] HilbertSU2 :=
  let d := actualHilbertExterior (targetReference s.x) a.val p
  LinearMap.mk₂ ℝ (fun u v => d u v)
    (by intro u v w; simp only [map_add, ContinuousLinearMap.add_apply])
    (by intro t u v; simp only [map_smul, ContinuousLinearMap.smul_apply])
    (by intro u v w; exact map_add (d u) v w)
    (by intro t u v; exact map_smul (d u) t v)

private def targetBracketLinear (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) :
    TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] HilbertSU2 :=
  hilbertBracketLinear.compl₁₂ (a.val p).toLinearMap (a.val p).toLinearMap

private theorem targetD1Linear_self (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) (u : TangentSpace (𝓡 3) p) :
    targetD1Linear s a p u u = 0 :=
  nativeSmoothD1_self _ a.val p u

private theorem targetBracketLinear_self (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) (u : TangentSpace (𝓡 3) p) :
    targetBracketLinear s a p u u = 0 := by
  change adjoint (toActual (a.val p u)) (a.val p u) = 0
  simp [adjoint_apply]

private def targetQuadraticTraceTensor (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) : TangentSpace (𝓡 3) p [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  cyclicPairingAlternating signedTraceLinear (a.val p).toLinearMap
    (targetD1Linear s a p) (targetD1Linear_self s a p)

private def targetCubicTraceTensor (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) : TangentSpace (𝓡 3) p [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  cyclicPairingAlternating signedTraceLinear (a.val p).toLinearMap
    (targetBracketLinear s a p) (targetBracketLinear_self s a p)

/-- Two genuine trace coefficients, each in the same positive patched-cone frame. -/
def coneQuadraticTrace (s : TargetSetup) (a : TargetCore s) (p : Complement s.x.representative) : ℝ :=
  targetQuadraticTraceTensor s a p (targetConeFrame s p)

def coneCubicTrace (s : TargetSetup) (a : TargetCore s) (p : Complement s.x.representative) : ℝ :=
  targetCubicTraceTensor s a p (targetConeFrame s p)

private def targetCoordinateVector (s : TargetSetup) (p : Complement s.x.representative)
    (i : Fin 3) : TangentSpace (𝓡 3) p :=
  complementCoordinateFrame s.x.representative (1 : Circle) p (Pi.single i 1)

def targetConeRatio (s : TargetSetup) (p : Complement s.x.representative) : ℝ :=
  patchedConeVolumeRatio s.x.representative (s.degree : ℝ) (1 : Circle) p

private def targetRoundChartDensity (s : TargetSetup) (p : Complement s.x.representative) : ℝ :=
  chartDensity (complementCoordinates s.x.representative (1 : Circle) p)

private theorem target_true_coordinate_volume_factor (s : TargetSetup)
    (p : Complement s.x.representative) :
    patchedConeVolumeForm s.x.representative (s.degree : ℝ) (1 : Circle) p (targetCoordinateVector s p) =
      targetRoundChartDensity s p * targetConeRatio s p := by
  rw [patchedConeVolumeForm_ambient]
  unfold targetCoordinateVector targetConeRatio targetRoundChartDensity
  rw [nativeCoordinateFrame_outward_det]
  ring

private theorem target_quadratic_trace_coordinate_transfer (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) :
    targetQuadraticTraceTensor s a p (targetCoordinateVector s p) =
      coneQuadraticTrace s a p * (targetRoundChartDensity s p * targetConeRatio s p) := by
  have h := nativeThreeForm_eq_cone_coefficient s.x.representative s.degree_ne_zero (1 : Circle) p
    (targetQuadraticTraceTensor s a p) (targetCoordinateVector s p)
  rw [target_true_coordinate_volume_factor] at h
  exact h

private theorem target_cubic_trace_coordinate_transfer (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) :
    targetCubicTraceTensor s a p (targetCoordinateVector s p) =
      coneCubicTrace s a p * (targetRoundChartDensity s p * targetConeRatio s p) := by
  have h := nativeThreeForm_eq_cone_coefficient s.x.representative s.degree_ne_zero (1 : Circle) p
    (targetCubicTraceTensor s a p) (targetCoordinateVector s p)
  rw [target_true_coordinate_volume_factor] at h
  exact h

private theorem native_trace_one_cycle_split
    (s : TargetSetup) (a : TargetCore s) (t : ℝ)
    (p : Complement s.x.representative) (i j k : Fin 3) :
    let B := affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order a
    (Matrix.trace (HonestLift.temporalCurvatureCoefficient (1 : Circle) B t p i *
      HonestLift.spatialCurvatureCoefficient (1 : Circle) B t p j k)).re =
      (1 / 2 : ℝ) *
        (ramp t * signedTracePair (a.val p (targetCoordinateVector s p i))
          (actualHilbertExterior (targetReference s.x) a.val p
            (targetCoordinateVector s p j) (targetCoordinateVector s p k)) +
        (ramp t)^2 * signedTracePair (a.val p (targetCoordinateVector s p i))
          (actualHilbertBracket a.val p (targetCoordinateVector s p j) (targetCoordinateVector s p k))) := by
  dsimp only
  rw [target_affine_native_time_slot_exact]
  unfold HonestLift.spatialCurvatureCoefficient
  rw [target_affine_native_curvature_reads_actual_two_rows]
  let x := a.val p (targetCoordinateVector s p i)
  let y := actualHilbertExterior (targetReference s.x) a.val p
    (targetCoordinateVector s p j) (targetCoordinateVector s p k)
  let z := actualHilbertBracket a.val p (targetCoordinateVector s p j) (targetCoordinateVector s p k)
  change (Matrix.trace (((1/2 : ℝ) • toMatrix x) *
    (ramp t • toMatrix y + (ramp t)^2 • toMatrix z))).re = _
  rw [← map_smul toMatrix, ← map_smul toMatrix, ← map_smul toMatrix, ← map_add toMatrix,
    ← signedTracePair_eq_actual_trace]
  simp only [signedTracePair, real_inner_smul_left, real_inner_smul_right, inner_add_right]
  ring

/-- Exact signed density on the actual cylinder, with the original chart
Jacobian cancelled rather than discarded and the true cone volume retained. -/
theorem target_signed_native_strip_density_has_two_actual_cone_rows
    (s : TargetSetup) (a : TargetCore s) (t : ℝ) (p : Complement s.x.representative) :
    -HonestLift.cylinderKappaDensity (1 : Circle)
      (affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order a) (t,p) =
      -(1 / (8 * Real.pi ^ 2)) *
        (ramp t * (targetConeRatio s p * coneQuadraticTrace s a p) +
          (ramp t)^2 * (targetConeRatio s p * coneCubicTrace s a p)) := by
  unfold HonestLift.cylinderKappaDensity orientedCoefficient
  simp only [Complex.add_re, smul_eq_mul]
  rw [native_trace_one_cycle_split, native_trace_one_cycle_split, native_trace_one_cycle_split]
  let v := targetCoordinateVector s p
  have algebra :
      (1/2 : ℝ) *
          (ramp t * signedTracePair (a.val p (v 0))
              (actualHilbertExterior (targetReference s.x) a.val p (v 1) (v 2)) +
            (ramp t)^2 * signedTracePair (a.val p (v 0))
              (actualHilbertBracket a.val p (v 1) (v 2))) +
        (1/2 : ℝ) *
          (ramp t * signedTracePair (a.val p (v 1))
              (actualHilbertExterior (targetReference s.x) a.val p (v 2) (v 0)) +
            (ramp t)^2 * signedTracePair (a.val p (v 1))
              (actualHilbertBracket a.val p (v 2) (v 0))) +
        (1/2 : ℝ) *
          (ramp t * signedTracePair (a.val p (v 2))
              (actualHilbertExterior (targetReference s.x) a.val p (v 0) (v 1)) +
            (ramp t)^2 * signedTracePair (a.val p (v 2))
              (actualHilbertBracket a.val p (v 0) (v 1))) =
      (1/2 : ℝ) * (ramp t * targetQuadraticTraceTensor s a p v +
        (ramp t)^2 * targetCubicTraceTensor s a p v) := by
    change _ = (1/2 : ℝ) *
      (ramp t * (signedTracePair (a.val p (v 0))
            (actualHilbertExterior (targetReference s.x) a.val p (v 1) (v 2)) +
          signedTracePair (a.val p (v 1))
            (actualHilbertExterior (targetReference s.x) a.val p (v 2) (v 0)) +
          signedTracePair (a.val p (v 2))
            (actualHilbertExterior (targetReference s.x) a.val p (v 0) (v 1))) +
        (ramp t)^2 * (signedTracePair (a.val p (v 0)) (actualHilbertBracket a.val p (v 1) (v 2)) +
          signedTracePair (a.val p (v 1)) (actualHilbertBracket a.val p (v 2) (v 0)) +
          signedTracePair (a.val p (v 2)) (actualHilbertBracket a.val p (v 0) (v 1))))
    ring
  change -((1 / (4 * Real.pi ^ 2)) * ((targetRoundChartDensity s p)⁻¹ * _)) = _
  rw [algebra, target_quadratic_trace_coordinate_transfer, target_cubic_trace_coordinate_transfer]
  have hp : targetRoundChartDensity s p ≠ 0 := (chartDensity_pos _).ne'
  field_simp [hp, Real.pi_ne_zero] <;> ring

#print axioms target_signed_native_strip_density_has_two_actual_cone_rows

example :
∀ (s : TargetSetup) (p : Complement s.x.representative),
  patchedConeVolumeForm s.x.representative (s.degree : ℝ) (1 : Circle) p
    (fun i : Fin 3 => complementCoordinateFrame s.x.representative (1 : Circle) p (Pi.single i 1)) =
      chartDensity (complementCoordinates s.x.representative (1 : Circle) p) *
        patchedConeVolumeRatio s.x.representative (s.degree : ℝ) (1 : Circle) p := target_true_coordinate_volume_factor

example :
∀ (s : TargetSetup) (a : TargetCore s) (t : ℝ) (p : Complement s.x.representative),
  -HonestLift.cylinderKappaDensity (1 : Circle)
    (affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order a) (t,p) =
    -(1 / (8 * Real.pi ^ 2)) *
      (((t + 1) / 2) *
        (patchedConeVolumeRatio s.x.representative (s.degree : ℝ) (1 : Circle) p *
          coneQuadraticTrace s a p) +
        (((t + 1) / 2)^2) *
        (patchedConeVolumeRatio s.x.representative (s.degree : ℝ) (1 : Circle) p *
          coneCubicTrace s a p)) := target_signed_native_strip_density_has_two_actual_cone_rows


private theorem norm_signed_trace_le (u v : HilbertSU2) :
    ‖signedTracePair u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  unfold signedTracePair
  have hminus : ‖(-2 : ℝ)‖ = 2 := by norm_num [Real.norm_eq_abs]
  rw [norm_mul, hminus, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) u v) (by norm_num)

private theorem sum_three_norm_le_of_each (x y z M : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖x+y+z‖ ≤ 3*M := by
  calc
    _ ≤ ‖x+y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ‖y‖ + ‖z‖ := add_le_add (norm_add_le x y) le_rfl
    _ ≤ _ := by linarith

private theorem target_cone_value_continuous (s : TargetSetup) (a : TargetCore s) (i : Fin 3) :
    Continuous (fun p : Complement s.x.representative => a.val p (targetConeFrame s p i)) := by
  let u := coneSmoothOneFormEvaluate s.x.representative (fun p => targetConeFrame s p i)
    (patchedConeFrame_contMDiff s.x.representative s.degree_ne_zero (1 : Circle) i) a.val
  exact ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp u.contMDiff).continuous

private theorem target_first_component_continuous (s : TargetSetup) (a : TargetCore s) (i j : Fin 3) :
    Continuous (fun p : Complement s.x.representative => actualFirstConeComponent s a p i j) := by
  let u := nativeComponent s.x.representative s.degree s.degree_ne_zero (targetReference s.x) a.val 1 ![i,j]
  have hu := (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 u).mp u.contMDiff
  exact hu.continuous

private theorem target_d1_cone_continuous (s : TargetSetup) (a : TargetCore s) (i j : Fin 3) :
    Continuous (fun p : Complement s.x.representative =>
      actualHilbertExterior (targetReference s.x) a.val p (targetConeFrame s p i) (targetConeFrame s p j)) := by
  simp_rw [actual_target_D1_is_antisymmetrized_first_cone_jet]
  exact (target_first_component_continuous s a i j).sub (target_first_component_continuous s a j i)

private theorem actual_quadratic_trace_continuous (s : TargetSetup) (a : TargetCore s) :
    Continuous (coneQuadraticTrace s a) := by
  have h (i j k : Fin 3) :
      Continuous (fun p : Complement s.x.representative =>
        signedTracePair (a.val p (targetConeFrame s p i))
          (actualHilbertExterior (targetReference s.x) a.val p (targetConeFrame s p j) (targetConeFrame s p k))) :=
    continuous_const.mul ((target_cone_value_continuous s a i).inner (target_d1_cone_continuous s a j k))
  exact ((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)

private theorem actual_cubic_trace_continuous (s : TargetSetup) (a : TargetCore s) :
    Continuous (coneCubicTrace s a) := by
  have h (i j k : Fin 3) :
      Continuous (fun p : Complement s.x.representative =>
        signedTracePair (a.val p (targetConeFrame s p i))
          (actualHilbertBracket a.val p (targetConeFrame s p j) (targetConeFrame s p k))) := by
    simp_rw [signedTracePair_eq_actual_trace, actualHilbertBracket, toMatrix_adjoint, toActual_coe]
    let m (i : Fin 3) (p : Complement s.x.representative) := toMatrix (a.val p (targetConeFrame s p i))
    have hm (i : Fin 3) : Continuous (m i) :=
      toMatrix.continuous.comp (target_cone_value_continuous s a i)
    have htr : Continuous (Matrix.trace : Matrix2 → ℂ) :=
      (Matrix.traceLinearMap (Fin 2) ℝ ℂ).continuous_of_finiteDimensional
    exact Complex.continuous_re.comp (htr.comp ((hm i).mul (((hm j).mul (hm k)).sub ((hm k).mul (hm j)))))
  exact ((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)

private def firstJetMagnitude (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) : ℝ :=
  ‖BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
    (targetReference s.x).val (targetReference s.x).property.1 a.val 1 p‖

/-- The original two actual density coefficients are genuinely cone L1.
The bound B is for the given original a, not a Sobolev embedding constant. -/
theorem actual_target_CS_cone_rows_integrable (s : TargetSetup) (a : TargetCore s) :
    Integrable (coneQuadraticTrace s a) (patchedConeMeasure s.x.representative (s.degree : ℝ)) ∧
      Integrable (coneCubicTrace s a) (patchedConeMeasure s.x.representative (s.degree : ℝ)) := by
  let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
  have hn : (0 : ℝ) < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite s.x.representative hn
  obtain ⟨B, hB, hb⟩ := actual_target_core_rows_have_one_global_bound s a
  have hJ : Integrable (firstJetMagnitude s a) μ :=
    (MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
      (actual_target_first_jet_is_physical_L2 s a)).norm
  have hd (p : Complement s.x.representative) (i j : Fin 3) :
      ‖actualHilbertExterior (targetReference s.x) a.val p (targetConeFrame s p i) (targetConeFrame s p j)‖ ≤
        2 * firstJetMagnitude s a p := by
    rw [actual_target_D1_is_antisymmetrized_first_cone_jet]
    exact (norm_sub_le _ _).trans (by
      unfold firstJetMagnitude
      linarith [actual_target_first_cone_component_bound s a p i j,
        actual_target_first_cone_component_bound s a p j i])
  have bound2 (p : Complement s.x.representative) (i j k : Fin 3) :
      ‖signedTracePair (a.val p (targetConeFrame s p i))
        (actualHilbertExterior (targetReference s.x) a.val p (targetConeFrame s p j) (targetConeFrame s p k))‖ ≤
        4 * B * firstJetMagnitude s a p := by
    apply (norm_signed_trace_le _ _).trans
    calc
      _ ≤ (2 * B) * (2 * firstJetMagnitude s a p) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hb p i) (by norm_num)) (hd p j k)
          (norm_nonneg _) (mul_nonneg (by norm_num) hB)
      _ = _ := by ring
  have bound3 (p : Complement s.x.representative) (i j k : Fin 3) :
      ‖signedTracePair (a.val p (targetConeFrame s p i))
        (actualHilbertBracket a.val p (targetConeFrame s p j) (targetConeFrame s p k))‖ ≤
        4 * B^3 := by
    apply (norm_signed_trace_le _ _).trans
    calc
      _ ≤ (2 * B) * (2 * B * B) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hb p i) (by norm_num)
        · apply (norm_adjoint_apply_le _ _).trans
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hb p j) (by norm_num)) (hb p k)
            (norm_nonneg _) (mul_nonneg (by norm_num) hB)
        · exact norm_nonneg _
        · exact mul_nonneg (by norm_num) hB
      _ = _ := by ring
  constructor
  · refine (hJ.const_mul (12*B)).mono' (actual_quadratic_trace_continuous s a).aestronglyMeasurable ?_
    filter_upwards [] with p
    calc
      _ ≤ 3*(4*B*firstJetMagnitude s a p) :=
        sum_three_norm_le_of_each _ _ _ _ (bound2 p 0 1 2) (bound2 p 1 2 0) (bound2 p 2 0 1)
      _ = _ := by ring
  · refine (integrable_const ((12 : ℝ)*B^3)).mono' (actual_cubic_trace_continuous s a).aestronglyMeasurable ?_
    filter_upwards [] with p
    calc
      _ ≤ 3*(4*B^3) :=
        sum_three_norm_le_of_each _ _ _ _ (bound3 p 0 1 2) (bound3 p 1 2 0) (bound3 p 2 0 1)
      _ = _ := by ring

#print axioms actual_target_CS_cone_rows_integrable

private theorem ramp_continuous : Continuous ramp :=
  (continuous_id.add continuous_const).div_const _

private theorem ramp_derivative (t : ℝ) : HasDerivAt ramp (1 / 2) t :=
  ((hasDerivAt_id t).add_const 1).div_const 2

theorem target_original_strip_time_moments :
    (∫ t in Icc (-1 : ℝ) 1, ramp t) = 1 ∧
      (∫ t in Icc (-1 : ℝ) 1, (ramp t)^2) = 2/3 := by
  let a : ℝ := -1
  let b : ℝ := 1
  have hab : a ≤ b := by norm_num [a,b]
  have h1 (t : ℝ) : HasDerivAt (fun u : ℝ => (ramp u)^2) (ramp t) t := by
    convert (ramp_derivative t).pow 2 using 1 <;> ring
  have h2 (t : ℝ) : HasDerivAt (fun u : ℝ => (2/3 : ℝ) * (ramp u)^3) ((ramp t)^2) t := by
    convert ((ramp_derivative t).pow 3).const_mul (2/3 : ℝ) using 1 <;> ring
  have hI1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => h1 t) (ramp_continuous.intervalIntegrable a b)
  have hI2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => h2 t) ((ramp_continuous.pow 2).intervalIntegrable a b)
  change (∫ t in Icc a b, ramp t) = 1 ∧
    (∫ t in Icc a b, (ramp t)^2) = 2/3
  constructor
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hI1]
    norm_num [a,b,ramp]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hI2]
    norm_num [a,b,ramp]

/-- Both canonical round Bochner rows retain precisely the actual cone density
and integrate to their original cone-measure values. -/
theorem target_round_cone_trace_integrals_exact (s : TargetSetup) (a : TargetCore s) :
    (Integrable (fun p => targetConeRatio s p * coneQuadraticTrace s a p)
        (complementMeasure s.x.representative) ∧
      (∫ q, coneQuadraticTrace s a q ∂patchedConeMeasure s.x.representative (s.degree : ℝ)) =
        ∫ q, targetConeRatio s q * coneQuadraticTrace s a q ∂complementMeasure s.x.representative) ∧
    (Integrable (fun p => targetConeRatio s p * coneCubicTrace s a p)
        (complementMeasure s.x.representative) ∧
      (∫ q, coneCubicTrace s a q ∂patchedConeMeasure s.x.representative (s.degree : ℝ)) =
        ∫ q, targetConeRatio s q * coneCubicTrace s a q ∂complementMeasure s.x.representative) := by
  obtain ⟨hQ,hC⟩ := actual_target_CS_cone_rows_integrable s a
  simpa only [targetConeRatio, smul_eq_mul] using
    And.intro
      (patchedConeMeasure_integral_of_integrable s.x.representative s.degree_ne_zero (1 : Circle)
        (coneQuadraticTrace s a) hQ)
      (patchedConeMeasure_integral_of_integrable s.x.representative s.degree_ne_zero (1 : Circle)
        (coneCubicTrace s a) hC)

theorem target_original_strip_measure_is_its_restricted_time_product (s : TargetSetup) :
    (HonestLift.cylinderMeasure s.x.representative).restrict (HonestLift.cylinderStrip s.x.representative) =
      ((volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)).prod (complementMeasure s.x.representative) := by
  unfold HonestLift.cylinderStrip HonestLift.cylinderMeasure
  exact (Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
    (ν := complementMeasure s.x.representative) (Icc (-1 : ℝ) 1)).symm

/-- The original Chern–Simons realization's strip-integrability obligation,
on the actual target setup and every original core element. -/
theorem the_original_target_core_has_its_integrable_signed_Chern_Simons_strip :
∀ (s : TargetSetup)
  (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order),
  IntegrableOn (fun z => -HonestLift.cylinderKappaDensity (1 : Circle)
    (affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order a) z)
    (HonestLift.cylinderStrip s.x.representative) (HonestLift.cylinderMeasure s.x.representative) := by
  intro s a
  unfold IntegrableOn
  rw [target_original_strip_measure_is_its_restricted_time_product]
  obtain ⟨⟨hq,_⟩,⟨hc,_⟩⟩ := target_round_cone_trace_integrals_exact s a
  have h1 : Integrable ramp ((volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)) :=
    ramp_continuous.continuousOn.integrableOn_Icc
  have h2 : Integrable (fun t : ℝ => (ramp t)^2) ((volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)) :=
    (ramp_continuous.pow 2).continuousOn.integrableOn_Icc
  have hp := ((h1.mul_prod hq).add (h2.mul_prod hc)).const_mul (-(1/(8*Real.pi^2)))
  apply hp.congr
  filter_upwards [] with z
  exact (target_signed_native_strip_density_has_two_actual_cone_rows s a z.1 z.2).symm

#print axioms the_original_target_core_has_its_integrable_signed_Chern_Simons_strip
#print axioms target_original_strip_time_moments
#print axioms target_round_cone_trace_integrals_exact

example :
∀ (s : TargetSetup) (a : TargetCore s),
  Integrable (coneQuadraticTrace s a) (patchedConeMeasure s.x.representative (s.degree : ℝ)) ∧
  Integrable (coneCubicTrace s a) (patchedConeMeasure s.x.representative (s.degree : ℝ)) :=
  actual_target_CS_cone_rows_integrable

example :
(∫ t in Icc (-1 : ℝ) 1, ramp t) = 1 ∧
  (∫ t in Icc (-1 : ℝ) 1, (ramp t)^2) = (2 : ℝ) / 3 :=
  target_original_strip_time_moments

example :
∀ (s : TargetSetup)
  (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order),
  IntegrableOn (fun z => -HonestLift.cylinderKappaDensity (1 : Circle)
    (affineNativeFamily s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order a) z)
    (HonestLift.cylinderStrip s.x.representative) (HonestLift.cylinderMeasure s.x.representative) :=
  the_original_target_core_has_its_integrable_signed_Chern_Simons_strip

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
