import Scalar883GCGermsV2
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04 GC06

/-- One direction. No seam smoothness, no preselected anchors, and no smoothness of
a target distance pulled through the seam as an extra premise: derive it by this
single local two-point metric identity and the actual source GC squared-distance theorem. -/
theorem local883_actual_GC_isometry_smooth
    (P T : MetricCoeff 4) (U O K L N R A B : Set (Coord 4)) (u c : Coord 4)
    (oU:IsOpen U) (cK:IsCompact K) (sK:K⊆U) (uK:u∈interior K)
    (sP:∀i j,ContDiffOn ℝ ∞ (fun y=>P y i j) U) (pP:∀y∈U,(P y).PosDef)
    (oO:IsOpen O) (cL:IsCompact L) (sL:L⊆O) (cL₀:c∈interior L)
    (sT:∀i j,ContDiffOn ℝ ∞ (fun y=>T y i j) O) (pT:∀y∈O,(T y).PosDef)
    (oN:IsOpen N) (cN:c∈N) (oR:IsOpen R) (denseR:Dense R)
    (oA:IsOpen A) (uA:u∈A) (oB:IsOpen B) (cB:c∈B)
    (φ ψ : Coord 4 → Coord 4)
    (fc:φ u=c) (bc:ψ c=u) (sf:ContinuousAt φ u) (sb:ContinuousAt ψ c)
    (rightInv:∀a∈B,φ (ψ a)=a)
    (eqD:∀a∈A,∀w∈A,intrinsicBoxDistance T O (φ a) (φ w) = intrinsicBoxDistance P U a w) :
    ∃ (a : Fin 4 → Coord 4) (H : OpenPartialHomeomorph (Coord 4) (Coord 4)),
      (∀ i,a i∈O∩N∩R) ∧
      LinearIndependent ℝ (fun i=>fderiv ℝ (fun y=>(intrinsicBoxDistance T O (a i) y)^2) c) ∧
      (∀ y,H y=fun i=>(intrinsicBoxDistance T O (a i) y)^2) ∧
      (φ =ᶠ[𝓝 u] (fun z => H.symm (fun i => (intrinsicBoxDistance P U (ψ (a i)) z)^2))) ∧
      ContDiffAt ℝ ∞ φ u := by
  obtain ⟨r,hr,law⟩:=scalar883_GC_germs P K U cK sK oU sP pP
  let X:=interior K ∩ A ∩ Metric.ball u r
  have ox:IsOpen X:=(isOpen_interior.inter oA).inter Metric.isOpen_ball
  have ux:u∈X:=⟨⟨uK,uA⟩,Metric.mem_ball_self hr⟩
  have small:ψ ⁻¹' X∈𝓝 c:=sb.preimage_mem_nhds (ox.mem_nhds (bc.symm ▸ ux))
  obtain ⟨s,hs,sub⟩:=Metric.mem_nhds_iff.mp small
  let N' := N ∩ B ∩ Metric.ball c s
  have on':IsOpen N':=(oN.inter oB).inter Metric.isOpen_ball
  have cn':c∈N':=⟨⟨cN,cB⟩,Metric.mem_ball_self hs⟩
  let S := fun a w => (intrinsicBoxDistance P U (ψ a) w)^2
  have scalar : ∀a∈O∩N'∩R, ContDiffAt ℝ ∞ (S a) u ∧
      (fun z=>(intrinsicBoxDistance T O a (φ z))^2) =ᶠ[𝓝 u] S a := by
    intro a ha
    have hn:a∈N':=ha.1.2
    have hX:ψ a∈X:=sub hn.2
    refine ⟨law (ψ a) (interior_subset hX.1.1) u (by simpa [dist_comm] using hX.2),?_⟩
    filter_upwards [oA.mem_nhds uA] with w hw
    have eq:=eqD (ψ a) hX.1.2 w hw
    rw [rightInv a hn.1.2] at eq
    exact congrArg (fun t:ℝ=>t^2) eq
  obtain ⟨a,H,good,li,ev,germ,sm⟩:=
    chart876_recovery_with_same_differentials T O L N' R c u oO cL sL cL₀ sT pT on' cn' oR denseR φ fc sf S scalar
  exact ⟨a,H,fun i=>⟨⟨(good i).1.1,(good i).1.2.1.1⟩,(good i).2⟩,li,ev,germ,sm⟩
#print axioms local883_actual_GC_isometry_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
