import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageOverlapsKeepTheirActualClassicalConvergence
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombAtlasKeepsItsActualSmoothRows

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

def ExpectedActualDelayedCoulombAtlasKeepsItsSameSmoothRows : Prop :=
  ∀ (I : Type u) (K O P U : I → Set E4) (z : I → I → E4) (a : I → I → ℝ),
    let T := fun i j (x : E4) => z i j + a i j • x
    let W := fun ij : I × I => U ij.1 ∩ T ij.1 ij.2 ⁻¹' U ij.2
    (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ O i ⊆ K i ∧ O i ⊆ Ball ∧
      IsOpen (U i) ∧ U i ⊆ O i) →
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
      (X : Submodule ℝ (Jet 2))
      (stage : I → ℕ → NativeCoulombStage X) (L : ∀ i, NativeCoulombLimit (K i) m)
      (g : ℕ → ℕ) (startC : I → ℕ)
      (H : (I × I) → E4 → Matrix2) (DH : (I × I) → Fin 4 → E4 → Matrix2),
      let A := fun i => nativeLimitValue basis (L i)
      let J := fun i => nativeLimitOrderedJet basis (L i)
      let B := fun i j k x => a i j • A j k (T i j x)
      let JB := fun i j l k x => (a i j)^2 • J j l k (T i j x)
      (∀ i, NativeCoulombLimitOf (O i) (P i) basis
        (fun n => stage i (g (startC i + n))) (L i)) →
      (∀ ij, ContinuousOn (H ij) (W ij) ∧
        ∀ x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ i j,
        (∀ k x, x ∈ W (i,j) → DH (i,j) k x = overlapRelativeRow (H (i,j)) (A i) (B i j) k x) ∧
        MatrixOverlapJet (W (i,j)) (H (i,j)) (DH (i,j))
          (overlapRelativeSecondRow (H (i,j)) (A i) (B i j) (J i) (JB i j))) →
      (∀ i k, ContDiffOn ℝ ∞ (A i k) (O i)) ∧
      ∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
        (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
        ∀ k x, x ∈ W (i,j) →
          derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
          derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j)) (A i) (B i j) k x


open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow
  (the_same_actual_stored_flat_coulomb_limit_is_smooth_on_its_physical_window)
open OriginalPhysicalStageOverlapsKeepTheirActualClassicalConvergence
  (the_actual_physical_overlap_weak_jet_keeps_its_own_classical_derivative)
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (actualTransitionDerivative the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative
    the_actual_relative_gauge_rows_make_the_same_transition_smooth)
open private transition_mul_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows

private def matrixRowRead : V →ₗ[ℝ] Matrix2 where
  toFun := matrixRead
  map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
  map_smul' r v := by
    ext i j
    rfl

theorem the_actual_delayed_coulomb_atlas_keeps_its_same_smooth_rows :
    ExpectedActualDelayedCoulombAtlasKeepsItsSameSmoothRows.{u} := by
  classical
  intro I K O P U z a T W hDomains m basis X stage L g startC H DH A J B JB hLimit hPoints hWeak
  have hA (i : I) (k : Fin 4) : ContDiffOn ℝ ∞ (A i k) (O i) := by
    obtain ⟨hK, hO, hOK, hOBall, _, _⟩ := hDomains i
    exact the_same_actual_stored_flat_coulomb_limit_is_smooth_on_its_physical_window
      basis (fun n => stage i (g (startC i + n))) (L i) hK hO hOK hOBall (hLimit i) k
  refine ⟨hA, ?_⟩
  intro i j
  let S := W (i,j)
  obtain ⟨_, _, _, hOiBall, hUi, hUiOi⟩ := hDomains i
  obtain ⟨_, _, _, _, hUj, hUjOj⟩ := hDomains j
  have hT : ContDiff ℝ ∞ (T i j) := by
    change ContDiff ℝ ∞ (fun x : E4 => z i j + a i j • x)
    exact contDiff_const.add (contDiff_id.const_smul _)
  have hS : IsOpen S := hUi.inter (hUj.preimage hT.continuous)
  have hSBall : (Homeomorph.refl E4) ⁻¹' S ⊆ Ball := by
    intro x hx
    exact hOiBall (hUiOi hx.1)
  have hAffine (x : E4) : Homeomorph.refl E4 x = (0 : E4) + (1 : ℝ) • x := by simp
  have hSMap : MapsTo (T i j) S (O j) := fun _ hx => hUjOj hx.2
  have hReads (k : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => matrixRead (A i k x)) S ∧
        ContDiffOn ℝ ∞ (fun x => matrixRead (B i j k x)) S := by
    have hB : ContDiffOn ℝ ∞ (B i j k) S :=
      ((hA j k).comp hT.contDiffOn hSMap).const_smul (a i j)
    exact ⟨matrixRowRead.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hA i k).mono fun _ hx => hUiOi hx.1),
      matrixRowRead.toContinuousLinearMap.contDiff.comp_contDiffOn hB⟩
  obtain ⟨hH, hSU2⟩ := hPoints (i,j)
  obtain ⟨hSigned, hJet⟩ := hWeak i j
  have hD (k : Fin 4) : ContinuousOn (DH (i,j) k) S := by
    have hH₀ : ContDiffOn ℝ 0 (H (i,j)) S := contDiffOn_zero.mpr hH
    have hLeft := (hReads k).1.of_le (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    have hRight := (hReads k).2.of_le (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    have hRow : ContDiffOn ℝ 0 (overlapRelativeRow (H (i,j)) (A i) (B i j) k) S :=
      (transition_mul_smooth hH₀ hRight).sub (transition_mul_smooth hLeft hH₀)
    exact hRow.continuousOn.congr (hSigned k)
  obtain ⟨hFirst, hRows⟩ :=
    the_actual_physical_overlap_weak_jet_keeps_its_own_classical_derivative S (Homeomorph.refl E4)
      0 1 (H (i,j)) (DH (i,j)) (overlapRelativeSecondRow (H (i,j)) (A i) (B i j) (J i) (JB i j))
      hS hSBall one_pos hAffine hH hD hJet
  have hRelative (k : Fin 4) (x : E4) (hx : x ∈ S) :
      derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j)) (A i) (B i j) k x :=
    (hRows k x hx).trans (hSigned k x hx)
  let h : E4 → SU2 := fun x => if hx : x ∈ S then ⟨H (i,j) x, hSU2 x hx⟩ else 1
  have hRead : EqOn (fun x => (h x : Matrix2)) (H (i,j)) S := by
    intro x hx
    simp [h, hx]
  have hFDeriv (x : E4) (hx : x ∈ S) :
      HasFDerivAt (fun y => (h y : Matrix2))
        (actualTransitionDerivative (fun k =>
          (h x : Matrix2) * matrixRead (B i j k x) - matrixRead (A i k x) * (h x : Matrix2))) x := by
    have hAt : DifferentiableAt ℝ (H (i,j)) x :=
      ((hFirst.differentiableOn (by norm_num)) x hx).differentiableAt (hS.mem_nhds hx)
    have hRebuild :=
      the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative.2.1 (fderiv ℝ (H (i,j)) x)
    change actualTransitionDerivative (fun k => derivativeRow (H (i,j)) k x) = _ at hRebuild
    rw [funext (fun k => hRelative k x hx)] at hRebuild
    have hOnS : (fun y => (h y : Matrix2)) =ᶠ[𝓝 x] H (i,j) :=
      mem_of_superset (hS.mem_nhds hx) hRead
    have hLift := (hRebuild.symm ▸ hAt.hasFDerivAt).congr_of_eventuallyEq hOnS
    simpa only [hRead hx, overlapRelativeRow] using hLift
  have hSmooth := the_actual_relative_gauge_rows_make_the_same_transition_smooth S h
    (fun k x => matrixRead (A i k x)) (fun k x => matrixRead (B i j k x)) hS hReads hFDeriv
  refine ⟨hSmooth.1.congr (fun x hx => (hRead hx).symm), ?_, ?_⟩
  · intro k
    exact (hSmooth.2.1 k).congr fun x hx => by
      change DH (i,j) k x =
        (h x : Matrix2) * matrixRead (B i j k x) - matrixRead (A i k x) * (h x : Matrix2)
      have hxRead : (h x : Matrix2) = H (i,j) x := hRead hx
      rw [hxRead]
      exact hSigned k x hx
  · intro k x hx
    exact ⟨hRows k x hx, hRelative k x hx⟩

end KnotHolonomy.ProofExecution20261113.OriginalDelayedCoulombAtlasKeepsItsActualSmoothRows
