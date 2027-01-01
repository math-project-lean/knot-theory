import Actual876FourLinearDifferentials
import Actual875ChartRecovery
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04 GC06
/-- Intermediate local analytic receiver. The assumption is scalar germ equality with a
smooth full-source distance for EACH eligible anchor, not seamlessness of the desired map.
The target anchors and true inverse are computed here rather than supplied. -/
theorem chart876_recovery_with_same_differentials (T : MetricCoeff 4) (O K N R : Set (Coord 4)) (c u : Coord 4)
    (ho : IsOpen O) (kk : IsCompact K) (ki : K ⊆ O) (hc : c∈interior K)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>T y i j) O) (hp : ∀ y∈O,(T y).PosDef)
    (oN : IsOpen N) (cn : c∈N) (oR : IsOpen R) (dr : Dense R)
    (φ : Coord 4 → Coord 4) (at0 : φ u=c) (continuous : ContinuousAt φ u)
    (S : Coord 4 → Coord 4 → ℝ)
    (scalar : ∀ a∈O∩N∩R,
      ContDiffAt ℝ ∞ (S a) u ∧
      (fun z => (intrinsicBoxDistance T O a (φ z))^2) =ᶠ[𝓝 u] S a) :
    ∃ (a : Fin 4 → Coord 4) (H : OpenPartialHomeomorph (Coord 4) (Coord 4)),
      (∀ i,a i∈O∩N∩R) ∧
      LinearIndependent ℝ (fun i=>fderiv ℝ (fun y=>(intrinsicBoxDistance T O (a i) y)^2) c) ∧
      (∀ y,H y=fun i=>(intrinsicBoxDistance T O (a i) y)^2) ∧
      (φ =ᶠ[𝓝 u] (fun z => H.symm (fun i => S (a i) z))) ∧
      ContDiffAt ℝ ∞ φ u := by
  obtain ⟨a,H,good,lin,ev,src,inv⟩:=target876_actual_four_differentials T O K N R c ho kk ki hc hs hp oN cn oR dr
  have eligible : ∀i,a i∈O∩N∩R := fun i=>(good i).1
  have co : ∀y,H y=fun i=>(intrinsicBoxDistance T O (a i) y)^2 := congrFun ev
  let s := fun z : Coord 4 => fun i : Fin 4 => S (a i) z
  have sm : ContDiffAt ℝ ∞ s u := contDiffAt_pi.mpr (fun i => (scalar _ (eligible i)).1)
  have v : ∀ᶠ z in 𝓝 u, ∀ i : Fin 4, (intrinsicBoxDistance T O (a i) (φ z))^2 = S (a i) z :=
    Filter.eventually_all.mpr fun i => (scalar _ (eligible i)).2
  have vect : (fun z => H (φ z)) =ᶠ[𝓝 u] s := by
    filter_upwards [v] with z hz
    rw [co]
    exact funext hz
  have cm : φ u∈H.source := at0.symm ▸ src
  have equ : φ =ᶠ[𝓝 u] (fun z => H.symm (s z)) := by
    filter_upwards [vect,continuous.preimage_mem_nhds (H.open_source.mem_nhds cm)] with z eq hz
    rw [← eq,H.left_inv hz]
  have atc : s u=H c := (vect.eq_of_nhds.symm.trans (congrArg H at0))
  have hh : ContDiffAt ℝ ∞ (fun z => H.symm (s z)) u :=
    (by simpa only [atc] using inv : ContDiffAt ℝ ∞ (H.symm : Coord 4 → Coord 4) (s u)).comp u sm
  exact ⟨a,H,eligible,lin,co,equ,hh.congr_of_eventuallyEq equ⟩
#print axioms chart876_recovery_with_same_differentials
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
