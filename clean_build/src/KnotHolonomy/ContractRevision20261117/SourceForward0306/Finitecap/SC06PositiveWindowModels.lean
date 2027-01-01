import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07SmoothProfile
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualUniformBoundaryGerm
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
def positiveWindow (r : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo 0 r,isOpen_Ioo⟩
local notation "IR" => 𝓘(ℝ,ℝ)
variable {r : ℝ}
def compareHeight (s : positiveWindow r) (tu : positiveWindow r × ℝ) : ℝ :=
  (1 - Real.smoothTransition tu.2) * tu.1.val + Real.smoothTransition tu.2 * s.val
theorem compareHeight_mem (s : positiveWindow r) (tu : positiveWindow r × ℝ) :
    compareHeight s tu ∈ Ioo 0 r := by
  apply (convex_Ioo (0 : ℝ) r) tu.1.property s.property
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
  ring
def slideHeight (s : positiveWindow r) (tu : positiveWindow r × ℝ) : positiveWindow r :=
  ⟨compareHeight s tu,compareHeight_mem s tu⟩
theorem slideHeight_smooth (s : positiveWindow r) :
    ContMDiff ((IR).prod IR) IR ∞ (slideHeight s) := by
  apply (ContMDiff.subtypeVal_comp_iff (positiveWindow r) _).mp
  have ht : ContMDiff ((IR).prod IR) IR ∞ (fun z : positiveWindow r × ℝ => z.1.val) :=
    (contMDiff_subtype_val (U := positiveWindow r)).comp contMDiff_fst
  have hu : ContMDiff ((IR).prod IR) IR ∞ (fun z : positiveWindow r × ℝ => Real.smoothTransition z.2) :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd
  exact ((contMDiff_const.sub hu).mul ht).add (hu.mul contMDiff_const)
theorem slideHeight_zero (s t : positiveWindow r) : slideHeight s (t,0) = t := by
  apply Subtype.ext; simp [slideHeight,compareHeight,Real.smoothTransition.zero_of_nonpos le_rfl]
theorem slideHeight_one (s t : positiveWindow r) : slideHeight s (t,1) = s := by
  apply Subtype.ext; simp [slideHeight,compareHeight,Real.smoothTransition.one_of_one_le le_rfl]
variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y] (J : ModelWithCorners ℝ E H)
def slideWindow (s : positiveWindow r) (z : (Y × positiveWindow r) × ℝ) : Y × positiveWindow r :=
  (z.1.1,slideHeight s (z.1.2,z.2))
theorem slideWindow_smooth (s : positiveWindow r) :
    ContMDiff ((J.prod IR).prod IR) (J.prod IR) ∞ (slideWindow (Y:=Y) s) :=
  (contMDiff_fst.comp contMDiff_fst).prodMk ((slideHeight_smooth s).comp
    ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
theorem slideWindow_zero (s : positiveWindow r) (p : Y × positiveWindow r) :
    slideWindow s (p,0) = p := Prod.ext rfl (slideHeight_zero _ _)
theorem slideWindow_one (s : positiveWindow r) (p : Y × positiveWindow r) :
    slideWindow s (p,1) = (p.1,s) := Prod.ext rfl (slideHeight_one _ _)
#print axioms slideWindow_smooth
#print axioms slideWindow_zero
#print axioms slideWindow_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
