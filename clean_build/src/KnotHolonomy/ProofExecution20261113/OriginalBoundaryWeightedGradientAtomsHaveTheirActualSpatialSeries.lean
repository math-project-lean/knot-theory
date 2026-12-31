import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
Spatial jet series for the original weighted boundary gradients.
The compact jet majorants are supplied as quantitative hypotheses.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 650000

open Set Filter Function Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryWeightedGradientAtomsHaveTheirActualSpatialSeries

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

def ExpectedWholeB2558 : Prop :=
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
  ∀ (P : WeightedFamily K), SeriesAnalyticGoal P →
  ∀ (V : SmoothGradientOutput ν P) (A : SmoothConnection K)
    (pi : Perturbation) (cut : ℕ → Perturbation),
    (∀ m j : ℕ, cut m j = if j < m then pi j else 0) →
    ∀ (O : Set E₃), IsOpen O →
    ∀ (ψ : E₃ → Complement K), ContMDiffOn 𝓘(ℝ, E₃) (𝓡 3) ∞ ψ O →
    ∀ i : Fin 3,
      let atom (j : ℕ) (x : E₃) :=
        (V.gradient (lp.single 1 j (P.weight j)) A).val (ψ x)
          (patchedConeFrame K (ν : ℝ) 1 (ψ x) i)
      let finite (m : ℕ) (x : E₃) :=
        (V.gradient (cut m) A).val (ψ x) (patchedConeFrame K (ν : ℝ) 1 (ψ x) i)
      let row (x : E₃) := ∑' j : ℕ, coefficient P pi j • atom j x
      (∀ C : Set E₃, IsCompact C → C ⊆ O → ∀ k : ℕ,
        ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
          (∀ j x, x ∈ C → ‖iteratedFDerivWithin ℝ k (atom j) O x‖ ≤ M j) ∧
          Summable (fun j => |coefficient P pi j| * M j)) →
      (∀ m x, finite m x = ∑ j ∈ Finset.range m, coefficient P pi j • atom j x) ∧
      (∀ m k x, x ∈ O →
        iteratedFDerivWithin ℝ k (finite m) O x =
          ∑ j ∈ Finset.range m, coefficient P pi j • iteratedFDerivWithin ℝ k (atom j) O x) ∧
      (∀ x, x ∈ O → Summable (fun j => ‖coefficient P pi j • atom j x‖)) ∧
      (∀ k x, x ∈ O →
        Summable (fun j => ‖coefficient P pi j • iteratedFDerivWithin ℝ k (atom j) O x‖)) ∧
      ContDiffOn ℝ ∞ row O ∧
      (∀ k x, x ∈ O →
        iteratedFDerivWithin ℝ k row O x =
          ∑' j : ℕ, coefficient P pi j • iteratedFDerivWithin ℝ k (atom j) O x) ∧
      TendstoLocallyUniformlyOn finite row atTop O ∧
      (∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun m => iteratedFDerivWithin ℝ k (finite m) O)
        (iteratedFDerivWithin ℝ k row O) atTop O) ∧
      (∀ (C : Set E₃), C ⊆ O → ∀ (k : ℕ) (M : ℕ → ℝ),
        (∀ j, 0 ≤ M j) →
        (∀ j x, x ∈ C → ‖iteratedFDerivWithin ℝ k (atom j) O x‖ ≤ M j) →
        Summable (fun j => |coefficient P pi j| * M j) →
        ∀ m x, x ∈ C →
          ‖iteratedFDerivWithin ℝ k (finite m) O x - iteratedFDerivWithin ℝ k row O x‖ ≤
            ∑' j : ℕ, |coefficient P pi (j + m)| * M (j + m))

private theorem actual_finite_frame_sum
    (K : Representative) (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (P : WeightedFamily K)
    (hP : SeriesAnalyticGoal P) (V : SmoothGradientOutput ν P) (A : SmoothConnection K)
    (pi : Perturbation) (cut : ℕ → Perturbation)
    (hCut : ∀ m j : ℕ, cut m j = if j < m then pi j else 0)
    (m : ℕ) (p : Complement K) (i : Fin 3) :
    (V.gradient (cut m) A).val p (patchedConeFrame K (ν : ℝ) 1 p i) =
      ∑ j ∈ Finset.range m, coefficient P pi j •
        (V.gradient (lp.single 1 j (P.weight j)) A).val p
          (patchedConeFrame K (ν : ℝ) 1 p i) := by
  have hTail (j : ℕ) (hj : m ≤ j) : cut m j = 0 := by
    rw [hCut m j, ite_eq_right (Nat.not_lt.mpr hj)]
  obtain ⟨_, _, _, _, hForm, _, _, _⟩ :=
    (the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients K ν hν A).2.2
      P hP V m (cut m) hTail
  rw [hForm]
  simp only [Finset.sum_apply, Pi.smul_apply, sum_apply,
    smul_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coefficient, hCut m j, ite_eq_left (Finset.mem_range.mp hj)]
  rfl

private theorem smooth_actual_frame_row
    (K : Representative) (ν : ℕ) (hν : (ν : ℝ) ≠ 0)
    (G : SmoothConnection K) {O : Set E₃} {ψ : E₃ → Complement K}
    (hψ : ContMDiffOn 𝓘(ℝ, E₃) (𝓡 3) ∞ ψ O) (i : Fin 3) :
    ContDiffOn ℝ ∞
      (fun x => G.val (ψ x) (patchedConeFrame K (ν : ℝ) 1 (ψ x) i)) O := by
  exact ((G.property.2.comp (patchedConeFrame_contMDiff K hν 1 i)).comp_contMDiffOn hψ).contDiffOn

private theorem finite_frame_jet {O : Set E₃} (hO : IsOpen O)
    (atom : ℕ → E₃ → Mat₂) (a : ℕ → ℝ) (finite : ℕ → E₃ → Mat₂)
    (hAtom : ∀ j, ContDiffOn ℝ ∞ (atom j) O)
    (hFinite : ∀ m x, finite m x = ∑ j ∈ Finset.range m, a j • atom j x)
    (m k : ℕ) (x : E₃) (hx : x ∈ O) :
    iteratedFDerivWithin ℝ k (finite m) O x =
      ∑ j ∈ Finset.range m, a j • iteratedFDerivWithin ℝ k (atom j) O x := by
  have hEq : finite m = fun y => ∑ j ∈ Finset.range m, a j • atom j y :=
    funext (hFinite m)
  have hSmooth (j : ℕ) : ContDiffWithinAt ℝ k (atom j) O x :=
    ((hAtom j) x hx).of_le (by simp)
  rw [hEq, iteratedFDerivWithin_fun_sum_apply hO.uniqueDiffOn hx
    (fun j _ => (hSmooth j).const_smul (a j))]
  exact Finset.sum_congr rfl fun j _ =>
    iteratedFDerivWithin_const_smul_apply (a := a j) (hSmooth j) hO.uniqueDiffOn hx

private theorem taylor_of_local_jet_limits {O : Set E₃} (hO : IsOpen O)
    (finite : ℕ → E₃ → Mat₂) (row : E₃ → Mat₂)
    (jet : E₃ → FormalMultilinearSeries ℝ E₃ Mat₂)
    (hSmooth : ∀ m, ContDiffOn ℝ ∞ (finite m) O)
    (hValue : TendstoLocallyUniformlyOn finite row atTop O)
    (hJet : ∀ k, TendstoLocallyUniformlyOn
      (fun m => iteratedFDerivWithin ℝ k (finite m) O) (fun x => jet x k) atTop O) :
    HasFTaylorSeriesUpToOn ∞ row jet O := by
  have hf (m : ℕ) := (hSmooth m).ftaylorSeriesWithin hO.uniqueDiffOn
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    let e := continuousMultilinearCurryFin0 ℝ E₃ Mat₂
    have h₀ := (e.continuous.tendsto (jet x 0)).comp ((hJet 0).tendsto_at hx)
    have h₁ : Tendsto (fun m => finite m x) atTop (𝓝 ((jet x 0) 0)) := by
      simpa only [Function.comp_def, iteratedFDerivWithin_zero_eq_comp,
        LinearIsometryEquiv.apply_symm_apply, continuousMultilinearCurryFin0_apply, e] using h₀
    change (jet x 0) 0 = row x
    exact tendsto_nhds_unique h₁ (hValue.tendsto_at hx)
  · intro k hk x hx
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E₃) Mat₂
    have hD := curry.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hJet (k + 1))
    change TendstoLocallyUniformlyOn
      (fun m z => (iteratedFDerivWithin ℝ (k + 1) (finite m) O z).curryLeft)
      (fun z => (jet z (k + 1)).curryLeft) atTop O at hD
    have hA (m : ℕ) (z : E₃) (hz : z ∈ O) :
        HasFDerivAt (iteratedFDerivWithin ℝ k (finite m) O)
          ((iteratedFDerivWithin ℝ (k + 1) (finite m) O z).curryLeft) z :=
      ((hf m).fderivWithin k hk z hz).hasFDerivAt (hO.mem_nhds hz)
    exact (hasFDerivAt_of_tendstoLocallyUniformlyOn hO hD hA
      (fun z hz => (hJet k).tendsto_at hz) hx).hasFDerivWithinAt
  · intro k hk
    exact (hJet k).continuousOn (Frequently.of_forall fun m => (hf m).cont k hk)

private theorem norm_prefix_sub_tsum_le {k : ℕ}
    (f : ℕ → E₃ [×k]→L[ℝ] Mat₂) (u : ℕ → ℝ)
    (hu : Summable u) (hf : ∀ j, ‖f j‖ ≤ u j) (m : ℕ) :
    ‖(∑ j ∈ Finset.range m, f j) - ∑' j : ℕ, f j‖ ≤ ∑' j : ℕ, u (j + m) := by
  have hNorm : Summable (fun j => ‖f j‖) :=
    .of_nonneg_of_le (fun j => norm_nonneg (f j)) hf hu
  have hShiftNorm := (summable_nat_add_iff m).2 hNorm
  have hShiftBound := (summable_nat_add_iff m).2 hu
  rw [norm_sub_rev, ← hNorm.of_norm.sum_add_tsum_nat_add m, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hShiftNorm).trans
    (hShiftNorm.tsum_le_tsum (fun j => hf (j + m)) hShiftBound)

/-- The literal finite perturbation reads and their spatial jets converge to the
matrix series and its termwise derivatives on the given open set. -/
theorem the_same_weighted_boundary_gradient_atoms_have_their_actual_spatial_series :
    ExpectedWholeB2558 := by
  intro K ν hν P hP V A pi cut hCut O hO ψ hψ i
  dsimp only
  let atom (j : ℕ) (x : E₃) :=
    (V.gradient (lp.single 1 j (P.weight j)) A).val (ψ x)
      (patchedConeFrame K (ν : ℝ) 1 (ψ x) i)
  let finite (m : ℕ) (x : E₃) :=
    (V.gradient (cut m) A).val (ψ x) (patchedConeFrame K (ν : ℝ) 1 (ψ x) i)
  let a := coefficient P pi
  let row (x : E₃) := ∑' j : ℕ, a j • atom j x
  let jet (x : E₃) : FormalMultilinearSeries ℝ E₃ Mat₂ :=
    fun k => ∑' j : ℕ, a j • iteratedFDerivWithin ℝ k (atom j) O x
  intro hMajorants
  have hFinite (m : ℕ) (x : E₃) :
      finite m x = ∑ j ∈ Finset.range m, a j • atom j x :=
    actual_finite_frame_sum K ν hν.ne' P hP V A pi cut hCut m (ψ x) i
  have hAtom (j : ℕ) : ContDiffOn ℝ ∞ (atom j) O :=
    smooth_actual_frame_row K ν hν.ne' (V.gradient (lp.single 1 j (P.weight j)) A) hψ i
  have hSmooth (m : ℕ) : ContDiffOn ℝ ∞ (finite m) O :=
    smooth_actual_frame_row K ν hν.ne' (V.gradient (cut m) A) hψ i
  have hFiniteJet := finite_frame_jet hO atom a finite hAtom hFinite
  have bound_value {C : Set E₃} {M : ℕ → ℝ}
      (hM : ∀ j x, x ∈ C → ‖iteratedFDerivWithin ℝ 0 (atom j) O x‖ ≤ M j)
      (j : ℕ) (x : E₃) (hx : x ∈ C) : ‖a j • atom j x‖ ≤ |a j| * M j := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [norm_iteratedFDerivWithin_zero] using hM j x hx) (abs_nonneg _)
  have bound_jet {C : Set E₃} {k : ℕ} {M : ℕ → ℝ}
      (hM : ∀ j x, x ∈ C → ‖iteratedFDerivWithin ℝ k (atom j) O x‖ ≤ M j)
      (j : ℕ) (x : E₃) (hx : x ∈ C) :
      ‖a j • iteratedFDerivWithin ℝ k (atom j) O x‖ ≤ |a j| * M j := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM j x hx) (abs_nonneg _)
  have hValSum (x : E₃) (hx : x ∈ O) : Summable (fun j => ‖a j • atom j x‖) := by
    obtain ⟨M, _, hM, hSum⟩ :=
      hMajorants {x} isCompact_singleton (singleton_subset_iff.mpr hx) 0
    exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => bound_value hM j x (by simp)) hSum
  have hJetSum (k : ℕ) (x : E₃) (hx : x ∈ O) :
      Summable (fun j => ‖a j • iteratedFDerivWithin ℝ k (atom j) O x‖) := by
    obtain ⟨M, _, hM, hSum⟩ :=
      hMajorants {x} isCompact_singleton (singleton_subset_iff.mpr hx) k
    exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => bound_jet hM j x (by simp)) hSum
  have hValue : TendstoLocallyUniformlyOn finite row atTop O := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).mpr fun C hSub hC => ?_
    obtain ⟨M, _, hM, hSum⟩ := hMajorants C hC hSub 0
    exact (tendstoUniformlyOn_tsum_nat hSum (bound_value hM)).congr
      (.of_forall fun m x _ => (hFinite m x).symm)
  have hJet (k : ℕ) : TendstoLocallyUniformlyOn
      (fun m => iteratedFDerivWithin ℝ k (finite m) O) (fun x => jet x k) atTop O := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).mpr fun C hSub hC => ?_
    obtain ⟨M, _, hM, hSum⟩ := hMajorants C hC hSub k
    exact (tendstoUniformlyOn_tsum_nat hSum (bound_jet hM)).congr
      (.of_forall fun m x hx => (hFiniteJet m k x (hSub hx)).symm)
  have hTaylor := taylor_of_local_jet_limits hO finite row jet hSmooth hValue hJet
  have hDeriv (k : ℕ) (x : E₃) (hx : x ∈ O) :
      iteratedFDerivWithin ℝ k row O x = jet x k :=
    (hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hO.uniqueDiffOn hx).symm
  refine ⟨hFinite, hFiniteJet, hValSum, hJetSum, hTaylor.contDiffOn, hDeriv, hValue, ?_, ?_⟩
  · intro k
    exact (hJet k).congr_right (fun x hx => (hDeriv k x hx).symm)
  · intro C hSub k M _ hM hSum m x hx
    change ‖iteratedFDerivWithin ℝ k (finite m) O x - iteratedFDerivWithin ℝ k row O x‖ ≤ _
    rw [hFiniteJet m k x (hSub hx), hDeriv k x (hSub hx)]
    exact norm_prefix_sub_tsum_le
      (fun j => a j • iteratedFDerivWithin ℝ k (atom j) O x)
      (fun j => |a j| * M j) hSum (fun j => bound_jet hM j x hx) m

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryWeightedGradientAtomsHaveTheirActualSpatialSeries

