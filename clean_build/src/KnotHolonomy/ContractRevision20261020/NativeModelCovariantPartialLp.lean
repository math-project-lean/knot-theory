import KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Local L2 continuity of the literal partial-coefficient expression.
The SAME B and Gamma act on both the sequence and its single limiting
pair. The result permits the genuine integration-by-parts limit of the
actual normal-cover jet sequence, including the full axis neighborhood. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialLp
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev NativeCovariantCalculus
open NativeModelCovariantPartials NativeModelCovariantPartialBounds

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance : NormedAddCommGroup (W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedAddCommGroup (Model n →L[ℝ] W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem actualModelTensorCoefficient_aestronglyMeasurable
    (μ : Measure (Model n))
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (hf : AEStronglyMeasurable f μ) (index : Fin p → Fin n) :
    AEStronglyMeasurable (actualModelTensorCoefficient f index) μ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W
    (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j))).continuous.comp_aestronglyMeasurable hf

theorem actualModelPartialCoefficient_aestronglyMeasurable
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (μ : Measure (Model n)) (hB : AEStronglyMeasurable B μ)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (hf : AEStronglyMeasurable f μ) (hdf : AEStronglyMeasurable df μ)
    (i : Fin n) (index : Fin p → Fin n) :
    AEStronglyMeasurable (actualModelPartialCoefficient g B f df i index) μ := by
  have hfirst := actualModelTensorCoefficient_aestronglyMeasurable μ df hdf (Fin.cons i index)
  have heval : Continuous (fun a : (Model n →L[ℝ] W →L[ℝ] W) × W =>
      a.1 (EuclideanSpace.basisFun (Fin n) ℝ i) a.2) :=
    (continuous_fst.clm_apply continuous_const).clm_apply continuous_snd
  have hconn := heval.comp_aestronglyMeasurable
    (hB.prodMk (actualModelTensorCoefficient_aestronglyMeasurable μ f hf index))
  apply (hfirst.sub hconn).add
  apply Finset.aestronglyMeasurable_fun_sum
  intro slot hs
  apply Finset.aestronglyMeasurable_fun_sum
  intro l hl
  exact ((actualModelChristoffel_contDiff g l i (index slot)).continuous.aestronglyMeasurable).smul
    (actualModelTensorCoefficient_aestronglyMeasurable μ f hf (Function.update index slot l))

theorem actualModelPartialCoefficient_compact_L2_bound
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hB : ContinuousOn B U)
    (P : Set (Model n)) (hP : IsCompact P) (hsub : P ⊆ U) (p : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
        (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W),
        AEStronglyMeasurable f (volume.restrict P) →
        AEStronglyMeasurable df (volume.restrict P) →
        ∀ (i : Fin n) (index : Fin p → Fin n),
        eLpNorm (actualModelPartialCoefficient g B f df i index) 2 (volume.restrict P) ≤
          C * (eLpNorm df 2 (volume.restrict P) + eLpNorm f 2 (volume.restrict P)) := by
  obtain ⟨C,hC,hbound⟩ := actualModelPartialCoefficient_compact_bound g B U hB P hP hsub p
  refine ⟨‖C‖ₑ,enorm_lt_top,?_⟩
  intro f df hf hdf i index
  have hBm : AEStronglyMeasurable B (volume.restrict P) :=
    (hB.mono hsub).aestronglyMeasurable hP.measurableSet
  have hPm := actualModelPartialCoefficient_aestronglyMeasurable g B
    (volume.restrict P) hBm f df hf hdf i index
  calc
    _ ≤ eLpNorm (C • (fun z => ‖df z‖ + ‖f z‖)) 2 (volume.restrict P) := by
      apply eLpNorm_mono_ae_real hPm
      filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
      exact hbound f df z hz i index
    _ = ‖C‖ₑ * eLpNorm ((fun z => ‖df z‖) + (fun z => ‖f z‖)) 2 (volume.restrict P) :=
      eLpNorm_const_smul C _ 2 (volume.restrict P)
    _ ≤ ‖C‖ₑ * (eLpNorm (fun z => ‖df z‖) 2 (volume.restrict P) +
        eLpNorm (fun z => ‖f z‖) 2 (volume.restrict P)) :=
      mul_le_mul' le_rfl (eLpNorm_add_le (by norm_num))
    _ = _ := by rw [eLpNorm_norm df hdf,eLpNorm_norm f hf]

theorem actualModelPartialCoefficient_tendsto_L2
    {ι : Type*} {l : Filter ι}
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hB : ContinuousOn B U)
    (P : Set (Model n)) (hP : IsCompact P) (hsub : P ⊆ U)
    (f : ι → Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : ι → Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (f₀ : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df₀ : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (hf : ∀ N, AEStronglyMeasurable (f N) (volume.restrict P))
    (hdf : ∀ N, AEStronglyMeasurable (df N) (volume.restrict P))
    (hf₀ : AEStronglyMeasurable f₀ (volume.restrict P))
    (hdf₀ : AEStronglyMeasurable df₀ (volume.restrict P))
    (hconv : Tendsto (fun N => eLpNorm (f N-f₀) 2 (volume.restrict P)) l (𝓝 0))
    (hconvD : Tendsto (fun N => eLpNorm (df N-df₀) 2 (volume.restrict P)) l (𝓝 0))
    (i : Fin n) (index : Fin p → Fin n) :
    Tendsto (fun N => eLpNorm
      (actualModelPartialCoefficient g B (f N) (df N) i index -
        actualModelPartialCoefficient g B f₀ df₀ i index) 2 (volume.restrict P)) l (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := actualModelPartialCoefficient_compact_L2_bound g B U hB P hP hsub p
  have hsum : Tendsto (fun N => eLpNorm (df N-df₀) 2 (volume.restrict P) +
      eLpNorm (f N-f₀) 2 (volume.restrict P)) l (𝓝 0) := by
    simpa only [add_zero] using hconvD.add hconv
  have hupper : Tendsto (fun N => C * (eLpNorm (df N-df₀) 2 (volume.restrict P) +
      eLpNorm (f N-f₀) 2 (volume.restrict P))) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hsum (Or.inr hC.ne)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => bot_le)
  intro N
  dsimp only
  rw [← actualModelPartialCoefficient_sub]
  exact hbound (f N-f₀) (df N-df₀) ((hf N).sub hf₀) ((hdf N).sub hdf₀) i index

#print axioms actualModelPartialCoefficient_compact_L2_bound
#print axioms actualModelPartialCoefficient_tendsto_L2

end KnotHolonomy.ContractRevision20261020.NativeModelCovariantPartialLp
