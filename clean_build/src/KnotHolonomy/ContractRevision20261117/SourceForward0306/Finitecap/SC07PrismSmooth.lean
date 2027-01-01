import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PrismChartTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CompactChartGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07WithinIntegralSmooth
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01 ContinuousAlternatingMap
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)
local notation "Rt" => 𝓘(ℝ,ℝ)
local notation "IP" => I.prod Rt
variable [IsManifold I 1 M]

theorem nativePrism_smooth (hconv : Convex ℝ (range I)) (hclosed : IsClosed (range I))
    (k : ℕ) (A : NativeSmooth (M := M × ℝ) IP (k+1)) :
    nativeRawPrism I k A.val ∈ NativeSmooth (M := M) I k := by
  intro p z hz
  obtain ⟨S,hST,hzS,hS,hSC,hSU,hSN⟩ := compactConvexChartGerm I hconv hclosed p z hz
  let W := nativeCoordinate IP (k+1) A.val (p,0)
  have ha : ContDiffOn ℝ ∞ W (subSlab S) :=
    (A.property (p,0)).mono (by
      rw [timeChart_target I p]
      exact prod_mono hST Subset.rfl)
  have hk : ContDiffOn ℝ ∞ (prismK k W) S :=
    paramIntegral_smooth hS hSC hSU ((contractTime (X:=E) k) ∘ W)
      ((contractTime (X:=E) k).contDiff.comp_contDiffOn ha)
  have hb : ContDiffOn ℝ ∞ (nativeCoordinate I k (nativeRawPrism I k A.val) p) S :=
    hk.congr (fun _ hw => nativePrism_coordinate I k A p _ (hST hw))
  exact (hb z hzS).mono_of_mem_nhdsWithin hSN

theorem contractTime_smul (k : ℕ) (c : ℂ) (a : TimeForms (X := E) (k+1)) :
    contractTime k (c • a) = c • contractTime k a := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply,contractTime_eval]

def nativePrism (hconv : Convex ℝ (range I)) (hclosed : IsClosed (range I)) (k : ℕ) :
    NativeSmooth (M := M × ℝ) IP (k+1) →ₗ[ℂ] NativeSmooth (M := M) I k where
  toFun A := ⟨nativeRawPrism I k A.val,nativePrism_smooth I hconv hclosed k A⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext p
    let L := contractTime (X := E) k
    have ha := (L.continuous.comp (rawTimeSlice_continuous I (k+1) a p)).intervalIntegrable (μ := volume) 0 1
    have hb := (L.continuous.comp (rawTimeSlice_continuous I (k+1) b p)).intervalIntegrable (μ := volume) 0 1
    change (∫ t in (0:ℝ)..1, L (a.val (p,t) + b.val (p,t))) =
      (∫ t in (0:ℝ)..1, L (a.val (p,t))) + (∫ t in (0:ℝ)..1, L (b.val (p,t)))
    simp only [map_add]
    exact intervalIntegral.integral_add ha hb
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext p
    let L := contractTime (X := E) k
    have ha := (L.continuous.comp (rawTimeSlice_continuous I (k+1) a p)).intervalIntegrable (μ := volume) 0 1
    change (∫ t in (0:ℝ)..1, L (c • a.val (p,t))) = c • (∫ t in (0:ℝ)..1, L (a.val (p,t)))
    simp_rw [show ∀ t : ℝ, L (c • a.val (p,t)) = c • L (a.val (p,t)) from fun t => contractTime_smul k c _]
    exact (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ)
      (c • ContinuousLinearMap.id ℝ (BaseForms (X:=E) k)) ha)

#print axioms nativePrism_smooth
#print axioms nativePrism
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
