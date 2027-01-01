import ZeroTags036
import SectionCoordinates036
import KadBalance
import ActualLocalPair
import TangentRead036
import SimplifyOrbital036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
local notation "I₂" => 𝓘(ℝ,Axis2)
local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

open IsManifold
local notation "I₀" => 𝓘(ℝ,TE09.Plane)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace TE09.Plane M]
  [IsManifold I₀ ∞ M] [T2Space M] [CompactSpace M]

def vector_value (A : TE09.PositiveBaseAtlas M) (D : TE09Data A.tangentAtlas) (y : M) :
    Axis2 := D.sectionValue y

theorem tangent_local (A : TE09.PositiveBaseAtlas M) (D : TE09Data A.tangentAtlas)
    (W : M → Axis2) (Y : Axis2 → M) (x : Axis2) (R : Plane → Frame4) (a : ℝ)
    (hf : ContDiffAt ℝ ∞ (frameInv R) (axisBase x))
    (ha : axisFrame (R (axisBase x)) a) (hj : 0 < axisDet (R (axisBase x)))
    (hY : ContinuousAt Y x) (hW : ∀ᶠ u in 𝓝 x,
      ContMDiffAt I₀ I₂ ∞ W (Y u) ∧ Function.Bijective (mfderiv I₀ I₂ W (Y u)) ∧ W (Y u) = u) :
    let f : Axis2 → Axis2 := fun u => axisCoframe (R (axisBase u))
      (mfderiv I₀ I₂ W (Y u) (vector_value A D (Y u)))
    ContDiffAt ℝ ∞ f x ∧ (f x = 0 ↔ Y x ∈ D.zeros) ∧
      (f x = 0 → Function.Bijective (fderiv ℝ f x) ∧ jacSign f x = sectionSign D (Y x)) := by
  let f : Axis2 → Axis2 := fun u => axisCoframe (R (axisBase u))
    (mfderiv I₀ I₂ W (Y u) (vector_value A D (Y u)))
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (A.cover (Set.mem_univ (Y x)))
  let k : TE09.SmoothBaseChart M := A.chart i
  let e : OpenPartialHomeomorph M Axis2 := k.val
  let P : Axis2 → Axis2 := e ∘ Y
  let B : Axis2 → Axis2 := W ∘ e.symm
  let g : Axis2 → Axis2 := k.tangentChart.coefficient D.sectionValue
  have hx : Y x ∈ e.source := hi
  have hP : ContinuousAt P x := (e.continuousAt hx).comp hY
  obtain ⟨hw,hi₀,_⟩ := hW.self_of_nhds
  have hr := tag_inverse k W (Y x) hx hw hi₀
  have ht := tag_read D (Y x) i hi
  have hg : ContDiffAt ℝ ∞ g (P x) := ht.1
  have hge : g (P x) = 0 ↔ Y x ∈ D.zeros := ht.2.1
  have hgr : g (P x) = 0 → Function.Bijective (fderiv ℝ g (P x)) ∧
      jacSign g (P x) = sectionSign D (Y x) := ht.2.2
  have he : ∀ᶠ u in 𝓝 x, B (P u) = u ∧
      f u = axisCoframe (R (axisBase u)) (fderiv ℝ B (P u) (g (P u))) := by
    filter_upwards [hY.eventually (e.open_source.eventually_mem hx),hW] with u hu hW'
    constructor
    · change W (e.symm (e (Y u))) = u
      rw [e.left_inv hu]
      exact hW'.2.2
    · have hEq : tag_back k (Y u) (g (P u)) = vector_value A D (Y u) := by
        have h₀ : g (P u) = (k.tangentChart.frame (Y u)) (D.sectionValue (Y u)) :=
          k.tangentChart.coefficient_at D.sectionValue hu
        rw [h₀]
        exact (k.tangentFrame (Y u)).symm_apply_apply _
      have hb := tag_derivative k W (Y u) hu hW'.1 (g (P u))
      change fderiv ℝ B (P u) (g (P u)) = mfderiv I₀ I₂ W (Y u)
        (tag_back k (Y u) (g (P u))) at hb
      rw [hb,hEq]
  obtain ⟨h₁,h₂,h₃⟩ := tangent_read f g P B R x a hf ha hj hg hP hr.1 hr.2
    (he.mono (fun _ h => h.1)) (he.mono (fun _ h => h.2)) (fun h => (hgr h).1)
  exact ⟨h₁,h₂.trans hge,fun h => ⟨(h₃ h).1,(h₃ h).2.trans (hgr (h₂.mp h)).2⟩⟩
#print axioms vector_value
#print axioms tangent_local
end Knot036.Chart
end
