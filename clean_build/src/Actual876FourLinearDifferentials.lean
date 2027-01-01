import Actual876FourBasis

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04 GC06
theorem actual876_differentials_of_anchor_covectors {m:ℕ} (F:Phase m→ℝ) (a:Fin m→Coord m) (c:Coord m)
    (smooth:∀i,ContDiffAt ℝ ∞ F (a i,c))
    (ind : LinearIndependent ℝ (fun i=>anchorCov F c (a i))) :
    LinearIndependent ℝ (fun i=>fderiv ℝ (fun y=>F (a i,y)) c) := by
  let ev : (Coord m →L[ℝ] ℝ) →ₗ[ℝ] Coord m :=
    { toFun := fun L j => L (axisVector j)
      map_add' := by intro f g; rfl
      map_smul' := by intro k f; rfl }
  apply LinearIndependent.of_comp ev
  have e : (ev ∘ fun i=>fderiv ℝ (fun y=>F (a i,y)) c) = (fun i=>anchorCov F c (a i)) := by
    funext i j
    let P := (0 : Coord m →L[ℝ] Coord m).prod (ContinuousLinearMap.id ℝ (Coord m))
    have pin : HasFDerivAt (fun y:Coord m =>(a i,y)) P c := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id c)
    have f := ((smooth i).differentiableAt (by simp)).hasFDerivAt.comp c pin
    change fderiv ℝ (F ∘ fun y:Coord m =>(a i,y)) c (axisVector j) = _
    rw [f.fderiv]
    rfl
  simpa only [e] using ind
theorem target876_actual_four_differentials (T : MetricCoeff 4) (O K N R : Set (Coord 4)) (c : Coord 4)
    (ho : IsOpen O) (kk : IsCompact K) (ki : K ⊆ O) (hc : c∈interior K)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>T y i j) O) (hp : ∀ y∈O,(T y).PosDef)
    (oN : IsOpen N) (cn : c∈N) (oR : IsOpen R) (dr : Dense R) :
    let f := fun w : Phase 4=>(intrinsicBoxDistance T O w.1 w.2)^2
    ∃ (a : Fin 4 → Coord 4) (H : OpenPartialHomeomorph (Coord 4) (Coord 4)),
      (∀ i,a i∈O∩N∩R ∧ ContDiffAt ℝ ∞ f (a i,c)) ∧
      LinearIndependent ℝ (fun i=>fderiv ℝ (fun y=>f (a i,y)) c) ∧
      (H : Coord 4 → Coord 4)=(fun y i=>f (a i,y)) ∧ c∈H.source ∧
      ContDiffAt ℝ ∞ (H.symm : Coord 4 → Coord 4) (H c) := by
  obtain ⟨a,H,_B,_co,ind,good,e,src,inv⟩:=target876_actual_anchor_basis T O K N R c ho kk ki hc hs hp oN cn oR dr
  exact ⟨a,H,good,actual876_differentials_of_anchor_covectors _ a c (fun i=>(good i).2) ind,e,src,inv⟩
#print axioms target876_actual_four_differentials
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
