import Joint875FourProbe
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04 GC06
/-- Target box computation. The only metric in all four path infima is T. -/
theorem target876_actual_anchor_basis (T : MetricCoeff 4) (O K N R : Set (Coord 4)) (c : Coord 4)
    (ho : IsOpen O) (kk : IsCompact K) (ki : K ⊆ O) (hc : c∈interior K)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>T y i j) O) (hp : ∀ y∈O,(T y).PosDef)
    (oN : IsOpen N) (cn : c∈N) (oR : IsOpen R) (dr : Dense R) :
    let f := fun w : Phase 4=>(intrinsicBoxDistance T O w.1 w.2)^2
    ∃ (a : Fin 4 → Coord 4) (H : OpenPartialHomeomorph (Coord 4) (Coord 4))
      (B : Module.Basis (Fin 4) ℝ (Coord 4)),
      (∀ i,anchorCov f c (a i)=B i) ∧ LinearIndependent ℝ (fun i => anchorCov f c (a i)) ∧
      (∀ i,a i∈O ∩ N ∩ R ∧ ContDiffAt ℝ ∞ f (a i,c)) ∧
      (H : Coord 4 → Coord 4)=(fun y i=>f (a i,y)) ∧ c∈H.source ∧
      ContDiffAt ℝ ∞ (H.symm : Coord 4 → Coord 4) (H c) := by
  intro f
  let D := buildGC03 T K O O kk ki ho Subset.rfl ho hs hp
  let sm := fun q (hq : q∈O) i j => ((hs i j) q hq).contDiffAt (ho.mem_nhds hq)
  let nd := fun q (hq : q∈O) => (hp q hq).det_pos.ne'
  let A := buildGC04 D ki ho Subset.rfl sm nd
  let B := buildGC05 D A kk ki ho Subset.rfl sm nd
  let C := buildGC06 D A B kk ki ho Subset.rfl ho hs hp
  obtain ⟨δ,hd,_,rec⟩ := C.distance_smooth_minimum
  let J : Set (Phase 4) := {w | w.1∈interior K ∧ dist w.2 w.1 < δ}
  have oj : IsOpen J := (isOpen_interior.preimage continuous_fst).inter
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const)
  have cs (w : Phase 4) (hw : w∈J) : ContDiffAt ℝ ∞ f w := by
    have g : f =ᶠ[𝓝 w] normalSquare B := by
      filter_upwards [oj.mem_nhds hw] with v hv
      exact (rec _ (interior_subset hv.1) _ hv.2).2.2.1
    have tgt := (rec _ (interior_subset hw.1) _ hw.2).1
    exact (((normal_square_laws B ho sm).1 _ tgt).contDiffAt (B.chart.open_target.mem_nhds tgt)).congr_of_eventuallyEq g
  have cc : (c,c)∈J := ⟨hc,by simpa using hd⟩
  have g : f =ᶠ[𝓝 (c,c)] normalSquare B := by
    filter_upwards [oj.mem_nhds cc] with w hw
    exact (rec _ (interior_subset hw.1) _ hw.2).2.2.1
  obtain ⟨L,el,cl,_⟩ := anchorCovChart f c (cs _ cc) (fun v hv=>by
    rw [g.fderiv.fderiv_eq]; exact actual_mixed_anchor_nondegenerate A B C ki ho Subset.rfl sm hp c hc v hv)
  let Y := (fun z : Coord 4=>(z,c)) ⁻¹' J
  have oy : IsOpen Y := oj.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨a,Ba,la⟩ := regular_anchor_basis L el cl (N∩Y) R (oN.inter oy) ⟨cn,cc⟩ oR dr
  obtain ⟨H,eq,ch,si⟩ := tuple_inverse_of_anchor_basis f a c
    (fun i=>cs _ (la i).1.1.2) Ba (fun i=>(la i).2)
  have coeff : (fun i => anchorCov f c (a i)) = (fun i => Ba i) := funext fun i => (la i).2
  exact ⟨a,H,Ba,fun i=>(la i).2,coeff.symm ▸ Ba.linearIndependent,fun i=>⟨⟨⟨ki (interior_subset (la i).1.1.2.1),(la i).1.1.1⟩,(la i).1.2⟩,cs _ (la i).1.1.2⟩,eq,ch,si⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05.target876_actual_anchor_basis
