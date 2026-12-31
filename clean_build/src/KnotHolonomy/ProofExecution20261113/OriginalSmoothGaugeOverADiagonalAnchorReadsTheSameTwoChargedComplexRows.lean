import KnotHolonomy.ProofExecution20261113.OriginalSkewThreeRowsHaveTheirTrueSignedDeterminantAndEveryMinor
import KnotHolonomy.FullContracts20261013.BoundaryModelRetained

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood


open GaugeGeometry

open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
set_option maxHeartbeats 19400000
set_option maxRecDepth 14200
open OriginalSkewThreeRowsHaveTheirTrueSignedDeterminantAndEveryMinor
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open scoped ComplexConjugate
set_option maxHeartbeats 25100000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothGaugeOverADiagonalAnchorReadsTheSameTwoChargedComplexRows

private def topEntry (j : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  ({ toFun := fun Z => Z 0 j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix2 →ₗ[ℝ] ℂ).toContinuousLinearMap

private theorem matrix_entries (U : SU2) :
    let G := (U : Matrix2)
    Complex.normSq (G 0 0) + Complex.normSq (G 0 1) = 1 ∧
    G 1 0 = -star (G 0 1) ∧ G 1 1 = star (G 0 0) := by
  intro G
  have hleft : star G * G = 1 := U.property.1.1
  have hright : G * star G = 1 := U.property.1.2
  have hdet : G.det = 1 := U.property.2
  have hadj : G * G.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have hstar : star G = G.adjugate := calc
    star G = star G * (G * G.adjugate) := by rw [hadj, mul_one]
    _ = G.adjugate := by rw [← mul_assoc, hleft, one_mul]
  constructor
  · have h := congrArg (fun P : Matrix2 => (P 0 0).re) hright
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re] at h
    simpa [Complex.normSq_apply] using h
  · have h10 := congrArg (fun P : Matrix2 => P 1 0) hstar
    have h00 := congrArg (fun P : Matrix2 => P 0 0) hstar
    simp [Matrix.adjugate_fin_two] at h10 h00
    change star (G 0 1) = -G 1 0 at h10
    exact ⟨by linear_combination h10, h00.symm⟩

private theorem charged_entries (G B Y V : Matrix2) (s : ℝ)
    (h10 : G 1 0 = -star (G 0 1)) (h11 : G 1 1 = star (G 0 0))
    (hB : ∃ c : ℝ, B = c • BoundaryModel.generator)
    (hY : Y 0 0 = Complex.I * (s : ℂ))
    (hV : V = G * B - (Y + B) * G) :
    V 0 0 = -Complex.I * (s : ℂ) * G 0 0 + Y 0 1 * star (G 0 1) ∧
    V 0 1 + 2 * B 0 0 * G 0 1 =
      -Complex.I * (s : ℂ) * G 0 1 - Y 0 1 * star (G 0 0) := by
  obtain ⟨c, hc⟩ := hB
  have hb : B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = -B 0 0 := by
    rw [hc]
    simp [BoundaryModel.generator]
  rw [hV]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    h10, h11, hb.1, hb.2.1, hb.2.2, hY]
  constructor <;> ring

theorem the_actual_gauge_entries_obey_the_charged_equations_with_the_very_same_physical_determinant_and_adjugate_bound :
  ∀ (K : Representative) (ν : ℕ) (A : SmoothConnection K)
       (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
    (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
        ∃ a : ℝ, A.val p v = a • BoundaryModel.generator) →
    let T : SmoothConnection K := act g A
    let a := fun p => (g.val p : Matrix2) 0 0
    let b := fun p => (g.val p : Matrix2) 0 1
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ a ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b ∧
    ∀ p : Complement K,
      let e := patchedConeFrame K (ν : ℝ) 1 p
      let Y := fun j => T.val p (e j) - A.val p (e j)
      let s := fun j => (Y j 0 0).im
      let w := fun j => Y j 0 1
      let r := fun j => A.val p (e j) 0 0
      let P := Matrix.of fun (i j : Fin 3) => ![s j, (w j).re, (w j).im] i
      Complex.normSq (a p) + Complex.normSq (b p) = 1 ∧
      (∀ j, mvfderiv (𝓡 3) a p (e j) =
          -Complex.I * (s j : ℂ) * a p + w j * star (b p)) ∧
      (∀ j, mvfderiv (𝓡 3) b p (e j) + 2 * r j * b p =
          -Complex.I * (s j : ℂ) * b p - w j * star (a p)) ∧
      (-(1/3 : ℝ) * inner ℝ (formRows ν T p - formRows ν A p) (quadraticRows ν T A p) =
          -2 * P.det) ∧
      (∀ i j, |P.adjugate i j| ≤ ‖quadraticRows ν T A p‖) := by
  intro K ν A g hdiag T a b
  let G := fun x => (g.val x : Matrix2)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ G := g.property
  have hentry (i : Fin 2) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (topEntry i ∘ G) :=
    ((topEntry i).contDiff.contMDiff :
      ContMDiff 𝓘(ℝ, Matrix2) 𝓘(ℝ, ℂ) ∞ (topEntry i)).comp hG
  refine ⟨hentry 0, hentry 1, ?_⟩
  intro p e Y s w r P
  obtain ⟨hn, h10, h11⟩ := matrix_entries (g.val p)
  have hY (j : Fin 3) : Y j ∈ su2 :=
    su2.sub_mem (T.property.1 p (e j)) (A.property.1 p (e j))
  have hd (i : Fin 2) (j : Fin 3) :
      mvfderiv (𝓡 3) (topEntry i ∘ G) p (e j) = mvfderiv (𝓡 3) G p (e j) 0 i := by
    rw [mvfderiv_comp p (topEntry i).differentiableAt.mdifferentiableAt
      (hG.mdifferentiable (by simp) p), mvfderiv_eq_fderiv, (topEntry i).fderiv]
    rfl
  let V := fun j => mvfderiv (𝓡 3) G p (e j)
  have hvel (j : Fin 3) :
      V j = G p * A.val p (e j) - (Y j + A.val p (e j)) * G p := by
    let R : Matrix2 := ((g.val p)⁻¹ : SU2)
    have hinv : R * G p = 1 := by
      change (((g.val p)⁻¹ * g.val p : SU2) : Matrix2) = 1
      simp
    have hT : T.val p (e j) = G p * A.val p (e j) * R - V j * R :=
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act_apply g A p (e j)
    have hy : Y j + A.val p (e j) = T.val p (e j) := sub_add_cancel _ _
    rw [hy, hT, sub_mul, mul_assoc _ R, mul_assoc _ R, hinv, mul_one, mul_one,
      sub_sub_cancel]
  have hcharge (j : Fin 3) :
      V j 0 0 = -Complex.I * (s j : ℂ) * a p + w j * star (b p) ∧
      V j 0 1 + 2 * r j * b p = -Complex.I * (s j : ℂ) * b p - w j * star (a p) := by
    have h00 : Y j 0 0 = Complex.I * (s j : ℂ) :=
      congrArg (fun Z : Matrix2 => Z 0 0)
        (coordinateMatrix_matrixCoordinates ⟨Y j, hY j⟩).symm
    exact charged_entries (G p) (A.val p (e j)) (Y j) (V j) (s j)
      h10 h11 (hdiag p (e j)) h00 (hvel j)
  have hread : formRows ν T p - formRows ν A p = traceRows Y := by
    apply PiLp.ext
    intro i
    change (Real.sqrt 2)⁻¹ • T.val p (e i.1) i.2.1 i.2.2 -
        (Real.sqrt 2)⁻¹ • A.val p (e i.1) i.2.1 i.2.2 =
      (Real.sqrt 2)⁻¹ • (T.val p (e i.1) i.2.1 i.2.2 - A.val p (e i.1) i.2.1 i.2.2)
    rw [smul_sub]
  obtain ⟨hcubic, hminor, _⟩ :=
    the_normalized_physical_commutator_is_twice_the_adjugate_and_the_signed_cubic_is_negative_twice_the_determinant
      Y hY
  refine ⟨hn, ?_, ?_, ?_, hminor⟩
  · intro j
    exact (hd 0 j).trans (hcharge j).1
  · intro j
    exact (congrArg (fun z : ℂ => z + 2 * r j * b p) (hd 1 j)).trans (hcharge j).2
  · rw [hread]
    exact hcubic

end KnotHolonomy.ProofExecution20261113.OriginalSmoothGaugeOverADiagonalAnchorReadsTheSameTwoChargedComplexRows
