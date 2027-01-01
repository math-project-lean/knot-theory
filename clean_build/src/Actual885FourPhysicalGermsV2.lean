import Tri883ChartIsometry
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04 GC06
/-- A literal four-physical-distances packet. The physical scalar kernels are not
given derivatives or smoothness; they only match the underlying actual GC distances
on the open two-point domains.  Both directions of the given seam use one chart. -/
theorem four885_physical_packet
 (P T:MetricCoeff 4) (U O:Set (Coord 4)) (oU:IsOpen U) (oO:IsOpen O)
 (sP:∀i j,ContDiffOn ℝ ∞ (fun y=>P y i j) U) (pP:∀y∈U,(P y).PosDef)
 (sT:∀i j,ContDiffOn ℝ ∞ (fun y=>T y i j) O) (pT:∀y∈O,(T y).PosDef)
 (E:OpenPartialHomeomorph (Coord 4) (Coord 4)) (A:Set (Coord 4)) (oA:IsOpen A)
 (As:A⊆E.source) (aU:A⊆U) (into:MapsTo E A O)
 (eq:∀a∈A,∀w∈A,intrinsicBoxDistance T O (E a) (E w)=intrinsicBoxDistance P U a w)
 (F G:Coord 4→Coord 4→ℝ)
 (f:∀a∈A,∀b∈A,F a b=(intrinsicBoxDistance P U a b)^2)
 (g:∀a∈E '' A,∀b∈E '' A,G a b=(intrinsicBoxDistance T O a b)^2)
 (u:Coord 4) (ua:u∈A) (N R:Set (Coord 4)) (on':IsOpen N) (hn:E u∈N)
 (oR:IsOpen R) (dr:Dense R):
  let c:=E u
  ∃ (a:Fin 4→Coord 4) (H:OpenPartialHomeomorph (Coord 4) (Coord 4)) (Z:Set (Coord 4)),
    (∀i,a i∈O∩N∩R ∧ a i∈E '' A) ∧
    LinearIndependent ℝ (fun i=>fderiv ℝ (G (a i)) c) ∧ c∈H.source ∧
    IsOpen Z ∧ c∈Z ∧ Z⊆H.source ∧ ContDiffOn ℝ ∞ (H:Coord 4→Coord 4) Z ∧
    ContDiffAt ℝ ∞ (H.symm:Coord 4→Coord 4) (H c) ∧
    (∀z∈E '' A,H z=fun i=>G (a i) z) ∧
    (∀z∈A,H (E z)=fun i=>F (E.symm (a i)) z) ∧
    ContDiffOn ℝ ∞ (E:Coord 4→Coord 4) A ∧
    ContDiffOn ℝ ∞ (E.symm:Coord 4→Coord 4) (E '' A) :=by
  intro c
  let B:=E '' A
  have oB:IsOpen B:=E.isOpen_image_of_subset_source oA As
  have cB:c∈B:=⟨u,ua,rfl⟩
  obtain ⟨K,ck,ki,ic⟩:=compact883_neighborhood O oO c (into ua)
  obtain ⟨r,hr,sm⟩:=scalar883_GC_germs T K O ck ki oO sT pT
  have r2:0<r/2:=by positivity
  let N₀:=((N∩B)∩interior K)∩Metric.ball c (r/2)
  have oN₀:IsOpen N₀:=((on'.inter oB).inter isOpen_interior).inter Metric.isOpen_ball
  have cn₀:c∈N₀:=⟨⟨⟨hn,cB⟩,ic⟩,Metric.mem_ball_self r2⟩
  obtain ⟨a,H,good,lin,eH,src,inv⟩:=target876_actual_four_differentials T O K N₀ R c oO ck ki ic sT pT oN₀ cn₀ oR dr
  have near:∀i,a i∈N₀:=fun i=>(good i).1.1.2
  have reg:∀i,a i∈O∩N∩R ∧ a i∈B:=fun i=>⟨⟨⟨(good i).1.1.1,(near i).1.1.1⟩,(good i).1.2⟩,(near i).1.1.2⟩
  have sG:∀i,fderiv ℝ (G (a i)) c=fderiv ℝ (fun y=>(intrinsicBoxDistance T O (a i) y)^2) c:=by
    intro i
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [oB.mem_nhds cB] with z hz
    exact g _ (reg i).2 _ hz
  have hli:LinearIndependent ℝ (fun i=>fderiv ℝ (G (a i)) c):=by simpa only [sG] using lin
  let Z:=H.source ∩ Metric.ball c (r/2)
  have smoothH:ContDiffOn ℝ ∞ (H:Coord 4→Coord 4) Z:=by
    intro z hz
    rw [eH]
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_pi.mpr
    intro i
    apply sm _ (interior_subset (near i).1.2) z
    calc dist z (a i) ≤ dist z c+dist c (a i):=dist_triangle _ _ _
         _ < r := by
           have l:=Metric.mem_ball.mp hz.2
           have k:=Metric.mem_ball.mp (near i).2
           rw [dist_comm c] ; linarith
  have fwd:∀z∈B,H z=fun i=>G (a i) z:=by
    intro z hz
    rw [congrFun eH z]
    exact funext (fun i=>(g _ (reg i).2 _ hz).symm)
  have comp : ∀z∈A,H (E z)=fun i=>F (E.symm (a i)) z:=by
    intro z hz
    rw [congrFun eH (E z)]
    funext i
    obtain ⟨v,hv,he⟩:a i∈B:=(reg i).2
    rw [←he,E.left_inv (As hv)]
    change (intrinsicBoxDistance T O (E v) (E z))^2=F v z
    rw [eq v hv z hz,f v hv z hz]
  exact ⟨a,H,Z,reg,hli,src,H.open_source.inter Metric.isOpen_ball,⟨src,Metric.mem_ball_self r2⟩,
    inter_subset_left,smoothH,inv,fwd,comp,map883_GC_isometry_smooth_on P T U O oU oO sP pP sT pT E A oA As aU into eq⟩
#print axioms four885_physical_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
