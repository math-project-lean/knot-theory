import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open ASDSectors (SU2Model)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 26000000
set_option maxRecDepth 20000
open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalArbitraryOrdinaryTargetHasTheActualSmoothBranchAndTangentRows

universe u

section Branch

local notation "Z" => Model 4

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Z M]

/-- Restrict the input before composing, then restrict the output using the inverse.
Neither restriction changes the values of the two total functions. -/
private theorem restrict_branch
    (f : OpenPartialHomeomorph Z M) (a : M)
    (W B : Set Z) (hW : IsOpen W) (hB : IsOpen B) :
    let χ := extChartAt (𝓡 4) a
    ∃ F : OpenPartialHomeomorph Z Z,
      F.source = {z | z ∈ f.source ∩ W ∧ f z ∈ χ.source ∧ χ (f z) ∈ B} ∧
      F.target ⊆ χ.target ∩ B ∧
      (∀ z, F z = χ (f z)) ∧
      (∀ y, F.symm y = f.symm (χ.symm y)) := by
  intro χ
  let c : OpenPartialHomeomorph M Z :=
    { toPartialEquiv := χ
      open_source := isOpen_extChartAt_source a
      open_target := isOpen_extChartAt_target a
      continuousOn_toFun := continuousOn_extChartAt a
      continuousOn_invFun := continuousOn_extChartAt_symm a }
  let g := f.restr W
  let H := g.trans c
  let F := (H.symm.restr B).symm
  have hG : g.source = f.source ∩ W :=
    OpenPartialHomeomorph.restr_source' _ _ hW
  have hH (z : Z) :
      z ∈ H.source ↔ z ∈ f.source ∩ W ∧ f z ∈ χ.source := by
    change z ∈ (g.trans c).source ↔ _
    rw [OpenPartialHomeomorph.trans_source, hG]
    rfl
  have hT : F.target = H.target ∩ B := by
    change (H.symm.restr B).source = _
    rw [OpenPartialHomeomorph.restr_source' _ _ hB]
    rfl
  have hS (z : Z) : z ∈ F.source ↔ z ∈ H.source ∧ H z ∈ B := by
    constructor
    · intro hz
      have ht := F.map_source hz
      rw [hT] at ht
      have hs := H.map_target ht.1
      change F.symm (F z) ∈ H.source at hs
      rw [F.left_inv hz] at hs
      exact ⟨hs, ht.2⟩
    · rintro ⟨hz, hzB⟩
      have ht : H z ∈ F.target := by
        rw [hT]
        exact ⟨H.map_source hz, hzB⟩
      have hs := F.map_target ht
      change H.symm (H z) ∈ F.source at hs
      rwa [H.left_inv hz] at hs
  refine ⟨F, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · ext z
    rw [hS, hH]
    constructor
    · rintro ⟨⟨hz, hc⟩, hb⟩
      exact ⟨hz, hc, hb⟩
    · rintro ⟨hz, hc, hb⟩
      exact ⟨⟨hz, hc⟩, hb⟩
  · intro y hy
    have hyB : y ∈ B := by
      rw [hT] at hy
      exact hy.2
    have hs := (hS _).mp (F.map_target hy)
    have hc : f (F.symm y) ∈ χ.source := ((hH _).mp hs.1).2
    have ht : F (F.symm y) ∈ χ.target := χ.map_source hc
    rw [F.right_inv hy] at ht
    exact ⟨ht, hyB⟩

variable [IsManifold (𝓡 4) ∞ M]

/-- In the reverse direction the smoothness hypothesis for the physical inverse
is only available at images of the restricted physical source. -/
private theorem smooth_branch
    (f : OpenPartialHomeomorph Z M) (a : M) (W : Set Z)
    (F : OpenPartialHomeomorph Z Z)
    (hf : ∀ z ∈ f.source ∩ W,
      ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ f z ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ f.symm (f z)) :
    let χ := extChartAt (𝓡 4) a
    (∀ z ∈ F.source, z ∈ f.source ∩ W ∧ f z ∈ χ.source) →
    F.target ⊆ χ.target →
    (∀ z, F z = χ (f z)) →
    (∀ y, F.symm y = f.symm (χ.symm y)) →
    ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
    ∀ z ∈ F.source, χ.symm (F z) = f z := by
  intro χ hs ht hfor hinv
  have hbase (z : Z) (hz : z ∈ F.source) : χ.symm (F z) = f z := by
    rw [hfor z]
    exact χ.left_inv (hs z hz).2
  have hback (y : Z) (hy : y ∈ F.target) : f (F.symm y) = χ.symm y := by
    have h := hbase _ (F.map_target hy)
    rw [F.right_inv hy] at h
    exact h.symm
  refine ⟨?_, ?_, hbase⟩
  · have hform : (F : Z → Z) = χ ∘ (f : Z → M) := funext hfor
    rw [hform]
    intro z hz
    have hsrc := hs z hz
    have hd := (hf z hsrc.1).1
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ χ (f z) :=
      contMDiffAt_extChartAt' (by
        rw [← extChartAt_source (𝓡 4) a]
        exact hsrc.2)
    exact (hc.comp z hd).contDiffAt.contDiffWithinAt
  · have hform : (F.symm : Z → Z) = (f.symm : M → Z) ∘ χ.symm :=
      funext hinv
    rw [hform]
    intro y hy
    have hsrc := hs _ (F.map_target hy)
    have hd : ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ f.symm (χ.symm y) := by
      rw [← hback y hy]
      exact (hf _ hsrc.1).2
    have hc : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ χ.symm y :=
      (contMDiffOn_extChartAt_symm a).contMDiffAt
        ((isOpen_extChartAt_target a).mem_nhds (ht hy))
    exact (hd.comp y hc).contDiffAt.contDiffWithinAt

/-- The tangent-space cast from the germ equality is the identity in the
model. Apply it to an arbitrary vector before comparing with the chain rule. -/
private theorem tangent_of_branch
    (f : OpenPartialHomeomorph Z M) (a : M)
    (F : OpenPartialHomeomorph Z Z)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (z : Z) (hz : z ∈ F.source) :
    let χ := extChartAt (𝓡 4) a
    F z ∈ χ.target →
    (∀ w ∈ F.source, χ.symm (F w) = f w) →
    ∀ v : Z,
      (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) (fun w => f w) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) =
      (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) χ.symm (F z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm
          (fderiv ℝ (fun w => F w) z v))) := by
  intro χ ht hbase v
  let g := χ.symm ∘ (F : Z → Z)
  have hgerm : (fun w => f w) =ᶠ[𝓝 z] g := by
    filter_upwards [F.open_source.mem_nhds hz] with w hw
    exact (hbase w hw).symm
  have hmf := hgerm.mfderiv_eq (I := 𝓘(ℝ,Z)) (I' := 𝓡 4)
  let u₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v
  have hval :
      (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) (fun w => f w) z u₀) =
      (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) g z u₀) := by
    have hcast := congrArg (fun op => op u₀) hmf
    change mfderiv 𝓘(ℝ,Z) (𝓡 4) (fun w => f w) z u₀ =
      tangentSpaceCast (𝓡 4) (g z) (f z)
        (mfderiv 𝓘(ℝ,Z) (𝓡 4) g z u₀) at hcast
    exact hcast
  have hc : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ χ.symm (F z) :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ht)
  have hlocal := hF.contDiffAt (F.open_source.mem_nhds hz)
  have hcomp := mfderiv_comp z (hc.mdifferentiableAt (by simp))
    (hlocal.contMDiffAt.mdifferentiableAt (by simp))
  have hcompv := congrArg (fun op => op u₀) hcomp
  have hd :
      mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,Z) (F : Z → Z) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm
        (fderiv ℝ (F : Z → Z) z v) := by
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  calc
    _ = (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) g z u₀) := hval
    _ = (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) χ.symm (F z)
          (mfderiv 𝓘(ℝ,Z) 𝓘(ℝ,Z) (F : Z → Z) z u₀)) := hcompv
    _ = _ := congrArg
      (fun u => (show Z from mfderiv 𝓘(ℝ,Z) (𝓡 4) χ.symm (F z) u)) hd

/-- Expand in the fixed stereographic frame at the target coordinates. -/
private theorem model_rows (L : Z →L[ℝ] Z) (w : Z) :
    L w = ∑ j : Fin 4, w.ofLp j • L (S4StereographicMetric.basis j) := by
  have hsum : ∑ j : Fin 4, w.ofLp j • S4StereographicMetric.basis j = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      S4StereographicMetric.basis] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  calc
    L w = L (∑ j : Fin 4, w.ofLp j • S4StereographicMetric.basis j) :=
      congrArg L hsum.symm
    _ = ∑ j : Fin 4, L (w.ofLp j • S4StereographicMetric.basis j) :=
      map_sum L _ _
    _ = ∑ j : Fin 4, w.ofLp j • L (S4StereographicMetric.basis j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact map_smul L (w.ofLp j) (S4StereographicMetric.basis j)

end Branch

theorem a_regular_source_has_the_full_branch_to_any_overlapping_ordinary_window_with_all_actual_tangent_rows :
  ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (f : OpenPartialHomeomorph (Model 4) M) (a : M)
    (W B : Set (Model 4)) (z₀ : Model 4),
    let χ := extChartAt (𝓡 4) a
    let δf := fun z => (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (fun w => f w) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    let e := S4StereographicMetric.basis
    let δ := fun y => (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) χ.symm y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    IsOpen W → IsOpen B → z₀ ∈ f.source → z₀ ∈ W → f z₀ ∈ χ.source → χ (f z₀) ∈ B →
    (∀ z ∈ f.source ∩ W, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ f.symm (f z)) →
    ∃ F : OpenPartialHomeomorph (Model 4) (Model 4),
      z₀ ∈ F.source ∧
      F.source = {z | z ∈ f.source ∩ W ∧ f z ∈ χ.source ∧ χ (f z) ∈ B} ∧
      F.target ⊆ χ.target ∩ B ∧
      (∀ z, F z = χ (f z)) ∧ (∀ y, F.symm y = f.symm (χ.symm y)) ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      ∀ z ∈ F.source,
        χ.symm (F z) = f z ∧
        (∀ v : Model 4, (δf z v : Model 4) =
          (δ (F z) (fderiv ℝ (fun w => F w) z v) : Model 4)) ∧
        ∀ i : Fin 4, (δf z (e i) : Model 4) =
          ∑ j : Fin 4, (fderiv ℝ (fun w => F w) z (e i)).ofLp j •
            (δ (F z) (e j) : Model 4) := by
  intro M _ _ _ f a W B z₀ χ δf e δ hW hB hz₀f hz₀W hz₀χ hz₀B hf
  obtain ⟨F, hsrc, htgt, hfor, hinv⟩ := restrict_branch f a W B hW hB
  have hz₀ : z₀ ∈ F.source := by
    rw [hsrc]
    exact ⟨⟨hz₀f, hz₀W⟩, hz₀χ, hz₀B⟩
  have hs (z : Model 4) (hz : z ∈ F.source) :
      z ∈ f.source ∩ W ∧ f z ∈ χ.source := by
    rw [hsrc] at hz
    exact ⟨hz.1, hz.2.1⟩
  have ht : F.target ⊆ χ.target := fun _ hy => (htgt hy).1
  obtain ⟨hF, hFi, hbase⟩ := smooth_branch f a W F hf hs ht hfor hinv
  refine ⟨F, hz₀, hsrc, htgt, hfor, hinv, hF, hFi, ?_⟩
  intro z hz
  have htan (v : Model 4) :
      (δf z v : Model 4) =
      (δ (F z) (fderiv ℝ (fun w => F w) z v) : Model 4) :=
    tangent_of_branch f a F hF z hz (ht (F.map_source hz)) hbase v
  refine ⟨hbase z hz, htan, ?_⟩
  intro i
  let L : Model 4 →L[ℝ] Model 4 := δ (F z)
  let w := fderiv ℝ (fun t => F t) z (e i)
  have hrow : L w = ∑ j : Fin 4, w.ofLp j • L (e j) :=
    model_rows L w
  calc
    (δf z (e i) : Model 4) =
        (δ (F z) (fderiv ℝ (fun t => F t) z (e i)) : Model 4) :=
      htan (e i)
    _ = ∑ j : Fin 4, w.ofLp j • L (e j) := hrow

end KnotHolonomy.ProofExecution20261113.OriginalArbitraryOrdinaryTargetHasTheActualSmoothBranchAndTangentRows
