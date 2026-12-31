import KnotHolonomy.Family.M1TrianglePlaneChart
import KnotHolonomy.Unknotting.DiagramEquivalence.helperArcGluing
import KnotHolonomy.Geometry.RegularArcClock
import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneDiagramAction

/-!
# Actual independent m1 RIII replacement

WIP: the approved full62 actual after Diagram/local replacement is not complete.
This initial public-forward gate uses only public arcs and public clock integrals.
Owned HANDOFF records every actual sourcecheck/session and unfinished supplier.
No named Conway/RI/torus conclusion is assumed.
-/
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Unknotting.DiagramEquivalence.Reidemeister
open scoped Manifold ContDiff BigOperators
namespace KnotHolonomy.Family.M1TriangleReplacement
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Unknotting.DiagramEquivalence.Reidemeister
abbrev beforeDiagram : Diagram := M1TrianglePlaneChart.diagram
abbrev localArc : Fin 3 → SourceArc := M1TrianglePlaneChart.arc
abbrev planeChart : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane := M1TrianglePlaneChart.plane

def clockPoint (t : ℝ) : Circle := Circle.exp (2*Real.pi/28*t)
def sourceTime (i : Fin 3) (s : ℝ) : ℝ :=
  14+28/(2*Real.pi)*Complex.arg
    ((((clockPoint 14)⁻¹*(localArc i).chart s : Circle) : ℂ))

-- Notation for the exact existing public-arc forward integrand.
-- This does not construct a new clock/SourceArc/tangle/Diagram.
private def forwardBump (l r s : ℝ) : ℝ :=
  (expNegInvGlue (s-l)*expNegInvGlue (r-s)) /
    (∫ u in l..r,expNegInvGlue (u-l)*expNegInvGlue (r-u))
private def forwardDensity (i : Fin 2) (s : ℝ) : ℝ :=
  (1/160)+(![1759/640,159/640] i)*forwardBump 0 (1/4) s+(1/640)*forwardBump 1 2 s

private theorem chart_horizontal_forward (s : ℝ) :
    (localArc 0).chart s=clockPoint (5/8+RegularArcClock.speedClock (forwardDensity 0) 0 s) := by
  change Circle.exp (2*Real.pi/28*((5/8:ℝ)+(1/160)*RegularArcClock.speedClock
    (fun u => forwardDensity 0 u/(1/160)) 0 s))=_
  unfold clockPoint RegularArcClock.speedClock
  rw [intervalIntegral.integral_div]
  congr 1
  norm_num; ring

private theorem chart_middle_forward (s : ℝ) :
    (localArc 2).chart s=clockPoint (139/8+RegularArcClock.speedClock (forwardDensity 1) 0 s) := by
  change Circle.exp (2*Real.pi/28*((139/8:ℝ)+(1/160)*RegularArcClock.speedClock
    (fun u => forwardDensity 1 u/(1/160)) 0 s))=_
  unfold clockPoint RegularArcClock.speedClock
  rw [intervalIntegral.integral_div]
  congr 1
  norm_num; ring

private theorem chart_vertical_forward (s : ℝ) :
    (localArc 1).chart s=clockPoint (7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-s))) := by
  change Circle.exp (2*Real.pi/28*((7:ℝ)+1*((-1)*
    ((5/8:ℝ)+(1/160)*RegularArcClock.speedClock
      (fun u => forwardDensity 0 u/(1/160)) 0 ((-1)*s)))))=_
  unfold clockPoint RegularArcClock.speedClock
  rw [intervalIntegral.integral_div]
  congr 1
  norm_num; ring
end KnotHolonomy.Family.M1TriangleReplacement

/- Source-only scalar supplier draft, not checked/appended.
   Consume public expNegInvGlue + intervalIntegral; no imported private proof.
-/
namespace KnotHolonomy.Family.M1TriangleReplacement
open MeasureTheory
private theorem forwardRaw_smooth (l r : ℝ) : ContDiff ℝ ∞
    (fun s : ℝ => expNegInvGlue (s-l)*expNegInvGlue (r-s)) := by fun_prop
private theorem forwardIntegral_pos {l r : ℝ} (hlr : l<r) :
    0<(∫u in l..r,expNegInvGlue (u-l)*expNegInvGlue (r-u)) := by
  apply intervalIntegral.integral_pos hlr (forwardRaw_smooth l r).continuous.continuousOn
    (fun s _ => mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
  refine ⟨(l+r)/2,⟨by linarith,by linarith⟩,?_⟩
  exact mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))
private theorem forwardBump_smooth (l r : ℝ) : ContDiff ℝ ∞ (forwardBump l r) := by
  unfold forwardBump
  fun_prop
private theorem forwardBump_nonneg {l r : ℝ} (hlr : l<r) (s : ℝ) : 0≤forwardBump l r s :=
  div_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) (forwardIntegral_pos hlr).le
private theorem forwardBump_zero_left (l r : ℝ) {s : ℝ} (hs : s≤l) : forwardBump l r s=0 := by
  simp [forwardBump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)]
private theorem forwardBump_zero_right (l r : ℝ) {s : ℝ} (hs : r≤s) : forwardBump l r s=0 := by
  simp [forwardBump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)]
private theorem forwardBump_integral_one {l r : ℝ} (hlr : l<r) :
    (∫u in l..r,forwardBump l r u)=1 := by
  unfold forwardBump
  rw [intervalIntegral.integral_div]
  exact div_self (forwardIntegral_pos hlr).ne'
private theorem forwardBump_integral_left (l r a b : ℝ) (ha : a≤l) (hb : b≤l) :
    (∫u in a..b,forwardBump l r u)=0 := by
  calc
    (∫u in a..b,forwardBump l r u)=(∫u in a..b,(0:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      change min a b≤u ∧ u≤max a b at hu
      exact forwardBump_zero_left l r (hu.2.trans (max_le ha hb))
    _=0 := by simp
private theorem forwardBump_integral_right (l r a b : ℝ) (ha : r≤a) (hb : r≤b) :
    (∫u in a..b,forwardBump l r u)=0 := by
  calc
    (∫u in a..b,forwardBump l r u)=(∫u in a..b,(0:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      change min a b≤u ∧ u≤max a b at hu
      exact forwardBump_zero_right l r ((le_min ha hb).trans hu.1)
    _=0 := by simp
private theorem forwardBump_integral_full {l r a b : ℝ} (hlr : l<r) (ha : a≤l) (hb : r≤b) :
    (∫u in a..b,forwardBump l r u)=1 := by
  have hi (x y : ℝ) : IntervalIntegrable (forwardBump l r) volume x y :=
    (forwardBump_smooth l r).continuous.intervalIntegrable x y
  have h1:=intervalIntegral.integral_add_adjacent_intervals (hi a l) (hi l r)
  have h2:=intervalIntegral.integral_add_adjacent_intervals (hi a r) (hi r b)
  calc
    (∫u in a..b,forwardBump l r u)=(∫u in a..r,forwardBump l r u)+(∫u in r..b,forwardBump l r u) := h2.symm
    _=(∫u in a..l,forwardBump l r u)+(∫u in l..r,forwardBump l r u)+(∫u in r..b,forwardBump l r u) := by rw [←h1]
    _=1 := by rw [forwardBump_integral_left l r a l ha le_rfl,forwardBump_integral_one hlr,
      forwardBump_integral_right l r r b le_rfl hb]; norm_num
private theorem forwardDensity_smooth (i : Fin 2) : ContDiff ℝ ∞ (forwardDensity i) := by
  unfold forwardDensity
  exact (contDiff_const.add (contDiff_const.mul (forwardBump_smooth 0 (1/4)))).add
    (contDiff_const.mul (forwardBump_smooth 1 2))
private theorem forwardDensity_pos (i : Fin 2) (s : ℝ) : 0<forwardDensity i s := by
  have h0:=forwardBump_nonneg (by norm_num : (0:ℝ)<1/4) s
  have h1:=forwardBump_nonneg (by norm_num : (1:ℝ)<2) s
  have hc : 0≤(![1759/640,159/640] i : ℝ) := by fin_cases i <;> norm_num
  unfold forwardDensity
  nlinarith [mul_nonneg hc h0]
end KnotHolonomy.Family.M1TriangleReplacement

/- Source-only actual scalar forward expressions, not checked/appended. -/
namespace KnotHolonomy.Family.M1TriangleReplacement
open MeasureTheory
private theorem forwardDensity_integral (i : Fin 2) (s : ℝ) :
    RegularArcClock.speedClock (forwardDensity i) 0 s=
      (1/160)*s+(![1759/640,159/640] i)*(∫u in (0:ℝ)..s,forwardBump 0 (1/4) u)+
      (1/640)*(∫u in (0:ℝ)..s,forwardBump 1 2 u) := by
  have h0 : IntervalIntegrable (fun _ : ℝ => (1/160:ℝ)) volume 0 s := continuous_const.intervalIntegrable _ _
  have ha : IntervalIntegrable (fun u : ℝ => (![1759/640,159/640] i)*forwardBump 0 (1/4) u) volume 0 s :=
    (continuous_const.mul (forwardBump_smooth 0 (1/4)).continuous).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun u : ℝ => (1/640)*forwardBump 1 2 u) volume 0 s :=
    (continuous_const.mul (forwardBump_smooth 1 2).continuous).intervalIntegrable _ _
  unfold RegularArcClock.speedClock forwardDensity
  rw [intervalIntegral.integral_add (h0.add ha) hb,intervalIntegral.integral_add h0 ha,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring
private theorem forwardDensity_integral_left (i : Fin 2) {s : ℝ} (hs : s≤0) :
    RegularArcClock.speedClock (forwardDensity i) 0 s=(1/160)*s := by
  rw [forwardDensity_integral,forwardBump_integral_left 0 (1/4) 0 s le_rfl hs,
    forwardBump_integral_left 1 2 0 s (by norm_num) (by linarith)]
  ring
private theorem forwardDensity_integral_right (i : Fin 2) {s : ℝ} (hs : 2≤s) :
    RegularArcClock.speedClock (forwardDensity i) 0 s=(1/160)*s+(![1759/640,159/640] i)+1/640 := by
  rw [forwardDensity_integral,forwardBump_integral_full (by norm_num : (0:ℝ)<1/4) le_rfl (by linarith : 1/4≤s),
    forwardBump_integral_full (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)≤1) hs]
  ring
private theorem forwardDensity_integral_quarter (i : Fin 2) :
    RegularArcClock.speedClock (forwardDensity i) 0 (1/4)=(1/160)*(1/4)+(![1759/640,159/640] i) := by
  rw [forwardDensity_integral,forwardBump_integral_one (by norm_num : (0:ℝ)<1/4),
    forwardBump_integral_left 1 2 0 (1/4) (by norm_num) (by norm_num)]
  ring
private theorem horizontal_clock_left {s : ℝ} (hs : s≤0) :
    (localArc 0).chart s=clockPoint (5/8+(1/160)*s) := by
  rw [chart_horizontal_forward,forwardDensity_integral_left 0 hs]
private theorem middle_clock_left {s : ℝ} (hs : s≤0) :
    (localArc 2).chart s=clockPoint (139/8+(1/160)*s) := by
  rw [chart_middle_forward,forwardDensity_integral_left 1 hs]
private theorem vertical_clock_right {s : ℝ} (hs : 0≤s) :
    (localArc 1).chart s=clockPoint (7-(5/8+(1/160)*(-s))) := by
  rw [chart_vertical_forward,forwardDensity_integral_left 0 (by linarith : -s≤0)]
-- No new clock constructor is defined; the real functions here remain literal
-- anonymous forward expressions of the actual frozen public arcs.
end KnotHolonomy.Family.M1TriangleReplacement

/- Source-only centered-arg public API draft, not checked/appended. -/
namespace KnotHolonomy.Family.M1TriangleReplacement
private theorem clockPoint_centered (t : ℝ) :
    (clockPoint 14)⁻¹*clockPoint t=Circle.exp (2*Real.pi/28*(t-14)) := by
  unfold clockPoint
  rw [←Circle.exp_neg,←Circle.exp_add]
  congr 1
  ring
private theorem centeredArg_clock {t : ℝ} (ht : t∈Ioo (0:ℝ) 28) :
    14+28/(2*Real.pi)*Complex.arg ((((clockPoint 14)⁻¹*clockPoint t : Circle) : ℂ))=t := by
  rw [clockPoint_centered]
  have hlo : -Real.pi<2*Real.pi/28*(t-14) := by nlinarith [Real.pi_pos,mul_pos Real.pi_pos ht.1]
  have hhi : 2*Real.pi/28*(t-14)≤Real.pi := by nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr ht.2)]
  rw [Circle.arg_exp hlo hhi]
  field_simp [Real.pi_ne_zero]
  ring
private theorem sourceTime_eq_of_chart (i : Fin 3) (s t : ℝ)
    (h : (localArc i).chart s=clockPoint t) (ht : t∈Ioo (0:ℝ) 28) : sourceTime i s=t := by
  unfold sourceTime
  rw [h]
  exact centeredArg_clock ht
private theorem sourceTime_chart_global (i : Fin 3) (s : ℝ) :
    (localArc i).chart s=clockPoint (sourceTime i s) := by
  symm
  unfold sourceTime clockPoint
  have he : 2*Real.pi/28*(14+28/(2*Real.pi)*Complex.arg
      ((((Circle.exp (2*Real.pi/28*14))⁻¹*(localArc i).chart s : Circle) : ℂ)))=
      2*Real.pi/28*14+Complex.arg ((((Circle.exp (2*Real.pi/28*14))⁻¹*(localArc i).chart s : Circle) : ℂ)) := by
    field_simp [Real.pi_ne_zero]
  rw [he,Circle.exp_add,Circle.exp_arg]
  group
theorem sourceTime_chart (i : Fin 3) (s : ℝ) (_hs : s∈Icc (-10:ℝ) 10) :
    (localArc i).chart s=clockPoint (sourceTime i s) := sourceTime_chart_global i s
end KnotHolonomy.Family.M1TriangleReplacement

/- Source-only actual finite-patch supplier, not checked/appended. -/
namespace KnotHolonomy.Family.M1TriangleReplacement
private theorem covered_iff_target (z : Circle) : covered localArc z ↔ ∃i : Fin 3,z∈(localArc i).chart.target := by
  constructor
  · rintro ⟨i,s,hs,he⟩
    refine ⟨i,?_⟩
    rw [←he]
    exact (localArc i).chart.map_source ((localArc i).source_eq.symm ▸ hs)
  · rintro ⟨i,hi⟩
    refine ⟨i,(localArc i).chart.symm z,(localArc i).source_eq ▸ (localArc i).chart.map_target hi,
      (localArc i).chart.right_inv hi⟩
def correction (i : Fin 3) (p : ℝ×ℝ) : Plane :=
  planeChart (riiiTemplate afterTime i p.2)-planeChart (riiiTemplate beforeTime i p.2)
theorem correction_zero (i : Fin 3) (u s : ℝ) (hs : 3/2≤|s|) : correction i (u,s)=0 := by
  unfold correction
  rw [riii_collar afterTime beforeTime i hs,sub_self]
private theorem correction_zero_horizontal (p : ℝ×ℝ) : correction 0 p=0 := by simp [correction,riiiTemplate]
private theorem correction_zero_vertical (p : ℝ×ℝ) : correction 1 p=0 := by simp [correction,riiiTemplate]
private theorem correction_native (i : Fin 3) : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) ∞
    (correction i) ((univ:Set ℝ) ×ˢ (localArc i).chart.source) := by
  have ha : ContDiff ℝ ∞ (fun p : ℝ×ℝ => planeChart (riiiTemplate afterTime i p.2)) :=
    planeChart.contMDiff.contDiff.comp ((riiiTemplate_smooth i).comp (contDiff_const.prodMk contDiff_snd))
  have hb : ContDiff ℝ ∞ (fun p : ℝ×ℝ => planeChart (riiiTemplate beforeTime i p.2)) :=
    planeChart.contMDiff.contDiff.comp ((riiiTemplate_smooth i).comp (contDiff_const.prodMk contDiff_snd))
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun p : ℝ×ℝ => (p.1,p.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact ((ha.sub hb).comp_contMDiff hp).contMDiffOn
private theorem correction_gluing_zero (i : Fin 3) (u s : ℝ) (hs : 2≤|s|) : correction i (u,s)=0 :=
  correction_zero i u s (by linarith)
def afterCurve : Circle → Plane := fun z => patchFamily localArc beforeDiagram.curve correction (0,z)
theorem afterCurve_smooth : ContMDiff (𝓡 1) 𝓘(ℝ,Plane) ∞ afterCurve :=
  (patchFamily_contMDiff localArc beforeDiagram.curve correction beforeDiagram.smooth correction_native correction_gluing_zero).comp
    (contMDiff_const.prodMk contMDiff_id)
theorem afterCurve_chart (i : Fin 3) (s : ℝ) (hs : s∈Ioo (-10:ℝ) 10) :
    afterCurve ((localArc i).chart s)=planeChart (riiiTemplate afterTime i s) := by
  have hsource : s∈(localArc i).chart.source := (localArc i).source_eq.symm ▸ hs
  rw [afterCurve,patchFamily_chart_apply localArc beforeDiagram.curve correction
    M1TrianglePlaneChart.arc_disjoint i 0 s hsource]
  rw [←M1TrianglePlaneChart.plane_template i s hs]
  unfold correction
  abel
theorem afterCurve_off_middle (z : Circle) (hz : z∉(localArc 2).chart.target) : afterCurve z=beforeDiagram.curve z := by
  have hsum : ∑i : Fin 3,(localArc i).extendFamily (correction i) (0,z)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    fin_cases i
    · unfold SourceArc.extendFamily
      split_ifs <;> simp [correction_zero_horizontal]
    · unfold SourceArc.extendFamily
      split_ifs <;> simp [correction_zero_vertical]
    · exact (localArc 2).extendFamily_eq_zero_off_target (correction 2) 0 z hz
  simp only [afterCurve,patchFamily,hsum,add_zero]
theorem after_no_other (z : Circle) (hz : afterCurve z∈planeChart '' modelDisk) : covered localArc z := by
  by_cases hc : covered localArc z
  · exact hc
  have hout : z∉(localArc 2).chart.target := fun h => hc ((covered_iff_target z).mpr ⟨2,h⟩)
  rw [afterCurve_off_middle z hout] at hz
  obtain ⟨i,hi⟩:=M1TrianglePlaneChart.no_other_strands z hz
  exact (covered_iff_target z).mpr ⟨i,hi⟩
theorem exterior_eq (z : Circle) (hz : ¬covered localArc z) : afterCurve z=beforeDiagram.curve z :=
  afterCurve_off_middle z (fun h => hz ((covered_iff_target z).mpr ⟨2,h⟩))
theorem afterCurve_boundary_germ (z : Circle) (hz : ∀i,z∉(localArc i).compactCore) :
    afterCurve =ᶠ[𝓝 z] beforeDiagram.curve := by
  have he : ∀ᶠy in 𝓝 z,∀i,y∉(localArc i).compactCore :=
    Filter.eventually_all.mpr (fun i => (localArc i).compactCore_isCompact.isClosed.isOpen_compl.mem_nhds (hz i))
  filter_upwards [he] with y hy
  exact patchFamily_eq_base_off_cores localArc beforeDiagram.curve correction correction_gluing_zero 0 y hy
end KnotHolonomy.Family.M1TriangleReplacement
/- Source-only actual CLOSED clock adapter, not yet checked/appended.
   forwardValue abbreviates the already-proved public-arc forward expressions;
   it builds no new SourceArc/clockDiffeomorph/family.
-/
namespace KnotHolonomy.Family.M1TriangleReplacement
private def forwardValue (i : Fin 3) (s : ℝ) : ℝ :=
  ![fun t => 5/8+RegularArcClock.speedClock (forwardDensity 0) 0 t,
    fun t => 7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-t)),
    fun t => 139/8+RegularArcClock.speedClock (forwardDensity 1) 0 t] i s
private theorem chart_forwardValue (i : Fin 3) (s : ℝ) : (localArc i).chart s=clockPoint (forwardValue i s) := by
  fin_cases i
  · exact chart_horizontal_forward s
  · exact chart_vertical_forward s
  · exact chart_middle_forward s
private theorem forwardValue_strictMono (i : Fin 3) : StrictMono (forwardValue i) := by
  intro x y hxy
  fin_cases i
  · have h:=RegularArcClock.speedClock_strictMono (forwardDensity 0) (forwardDensity_smooth 0).continuous
      (forwardDensity_pos 0) 0 hxy
    change 5/8+RegularArcClock.speedClock (forwardDensity 0) 0 x<5/8+RegularArcClock.speedClock (forwardDensity 0) 0 y
    linarith
  · have h:=RegularArcClock.speedClock_strictMono (forwardDensity 0) (forwardDensity_smooth 0).continuous
      (forwardDensity_pos 0) 0 (neg_lt_neg hxy)
    change 7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-x))<
      7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-y))
    linarith
  · have h:=RegularArcClock.speedClock_strictMono (forwardDensity 1) (forwardDensity_smooth 1).continuous
      (forwardDensity_pos 1) 0 hxy
    change 139/8+RegularArcClock.speedClock (forwardDensity 1) 0 x<139/8+RegularArcClock.speedClock (forwardDensity 1) 0 y
    linarith
private theorem forwardValue_endpoints (i : Fin 3) :
    forwardValue i (-10)=![9/16,57/16,277/16] i ∧ forwardValue i 10=![55/16,103/16,283/16] i := by
  fin_cases i
  · constructor
    · change 5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-10)=9/16
      rw [forwardDensity_integral_left 0 (by norm_num)]; norm_num
    · change 5/8+RegularArcClock.speedClock (forwardDensity 0) 0 10=55/16
      rw [forwardDensity_integral_right 0 (by norm_num)]; norm_num
  · constructor
    · change 7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-(-10)))=57/16
      rw [neg_neg,forwardDensity_integral_right 0 (by norm_num)]; norm_num
    · change 7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-10))=103/16
      rw [forwardDensity_integral_left 0 (by norm_num)]; norm_num
  · constructor
    · change 139/8+RegularArcClock.speedClock (forwardDensity 1) 0 (-10)=277/16
      rw [forwardDensity_integral_left 1 (by norm_num)]; norm_num
    · change 139/8+RegularArcClock.speedClock (forwardDensity 1) 0 10=283/16
      rw [forwardDensity_integral_right 1 (by norm_num)]; norm_num
private theorem forwardValue_closed_bounds (i : Fin 3) (s : ℝ) (hs : s∈Icc (-10:ℝ) 10) :
    forwardValue i s∈Icc (![9/16,57/16,277/16] i) (![55/16,103/16,283/16] i) := by
  have hl:=(forwardValue_strictMono i).monotone hs.1
  have hu:=(forwardValue_strictMono i).monotone hs.2
  rw [(forwardValue_endpoints i).1] at hl
  rw [(forwardValue_endpoints i).2] at hu
  exact ⟨hl,hu⟩
private theorem forwardValue_inside (i : Fin 3) (s : ℝ) (hs : s∈Icc (-10:ℝ) 10) :
    forwardValue i s∈Ioo (0:ℝ) 28 := by
  have h:=forwardValue_closed_bounds i s hs
  have hl : (0:ℝ)<(![9/16,57/16,277/16] i) := by fin_cases i <;> norm_num
  have hu : (![55/16,103/16,283/16] i : ℝ)<28 := by fin_cases i <;> norm_num
  exact ⟨hl.trans_le h.1,h.2.trans_lt hu⟩
private theorem sourceTime_eq_forward (i : Fin 3) (s : ℝ) (hs : s∈Icc (-10:ℝ) 10) : sourceTime i s=forwardValue i s :=
  sourceTime_eq_of_chart i s _ (chart_forwardValue i s) (forwardValue_inside i s hs)
theorem sourceTime_closed_bounds (i : Fin 3) (s : ℝ) (hs : s∈Icc (-10:ℝ) 10) :
    sourceTime i s∈Icc (![9/16,57/16,277/16] i) (![55/16,103/16,283/16] i) := by
  rw [sourceTime_eq_forward i s hs]
  exact forwardValue_closed_bounds i s hs
theorem sourceTime_strictMonoOn (i : Fin 3) : StrictMonoOn (sourceTime i) (Icc (-10:ℝ) 10) := by
  intro x hx y hy hxy
  rw [sourceTime_eq_forward i x hx,sourceTime_eq_forward i y hy]
  exact forwardValue_strictMono i hxy
theorem sourceTime_closed_endpoints (i : Fin 3) :
    sourceTime i (-10)=![9/16,57/16,277/16] i ∧ sourceTime i 10=![55/16,103/16,283/16] i := by
  rw [sourceTime_eq_forward i (-10) (by norm_num),sourceTime_eq_forward i 10 (by norm_num)]
  exact forwardValue_endpoints i
def sampleParameter : Fin 3 → ℝ := ![-1/4,0,1/4]
def sampleClock : Fin 3 → Fin 3 → ℝ :=
  ![![399/640,5/8,27/8],![29/8,51/8,4081/640],![11119/640,139/8,141/8]]
private theorem forwardValue_samples (i j : Fin 3) : forwardValue i (sampleParameter j)=sampleClock i j := by
  fin_cases i <;> fin_cases j
  · change 5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-1/4)=399/640
    rw [forwardDensity_integral_left 0 (by norm_num)]; norm_num
  · change 5/8+RegularArcClock.speedClock (forwardDensity 0) 0 0=5/8
    simp
  · change 5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (1/4)=27/8
    rw [forwardDensity_integral_quarter]; norm_num
  · change 7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-(-1/4)))=29/8
    have hn : -(-(1:ℝ)/4)=1/4 := by ring
    rw [hn,forwardDensity_integral_quarter]; norm_num
  · change 7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-0))=51/8
    simp; norm_num
  · change 7-(5/8+RegularArcClock.speedClock (forwardDensity 0) 0 (-(1/4)))=4081/640
    rw [forwardDensity_integral_left 0 (by norm_num)]; norm_num
  · change 139/8+RegularArcClock.speedClock (forwardDensity 1) 0 (-1/4)=11119/640
    rw [forwardDensity_integral_left 1 (by norm_num)]; norm_num
  · change 139/8+RegularArcClock.speedClock (forwardDensity 1) 0 0=139/8
    simp
  · change 139/8+RegularArcClock.speedClock (forwardDensity 1) 0 (1/4)=141/8
    rw [forwardDensity_integral_quarter]; norm_num
theorem sourceTime_samples (i j : Fin 3) : sourceTime i (sampleParameter j)=sampleClock i j := by
  rw [sourceTime_eq_forward i (sampleParameter j) (by fin_cases j <;> norm_num [sampleParameter])]
  exact forwardValue_samples i j
theorem chart_samples (i j : Fin 3) : (localArc i).chart (sampleParameter j)=clockPoint (sampleClock i j) := by
  rw [chart_forwardValue,forwardValue_samples]
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement
private theorem clockPoint_continuous : Continuous clockPoint := by
  unfold clockPoint
  exact (contMDiff_circleExp (m := ∞)).continuous.comp (continuous_const.mul continuous_id)
private theorem forwardValue_continuous (i : Fin 3) : Continuous (forwardValue i) := by
  have h0 := (RegularArcClock.speedClock_smooth (forwardDensity 0) (forwardDensity_smooth 0) 0).continuous
  have h1 := (RegularArcClock.speedClock_smooth (forwardDensity 1) (forwardDensity_smooth 1) 0).continuous
  fin_cases i
  · exact continuous_const.add h0
  · exact continuous_const.sub (continuous_const.add (h0.comp continuous_neg))
  · exact continuous_const.add h1
private theorem chart_continuous (i : Fin 3) : Continuous (localArc i).chart := by
  have he : (localArc i).chart = clockPoint ∘ forwardValue i := funext (chart_forwardValue i)
  rw [he]
  exact clockPoint_continuous.comp (forwardValue_continuous i)
private theorem template_continuous (u : ℝ) (i : Fin 3) : Continuous (fun s => riiiTemplate u i s) :=
  (riiiTemplate_smooth i).continuous.comp (continuous_const.prodMk continuous_id)
private theorem beforeCurve_chart_closed (i : Fin 3) (s : ℝ) (hs : s∈Icc (-10:ℝ) 10) :
    beforeDiagram.curve ((localArc i).chart s)=planeChart (riiiTemplate beforeTime i s) := by
  have he : EqOn (fun s => beforeDiagram.curve ((localArc i).chart s))
      (fun s => planeChart (riiiTemplate beforeTime i s)) (Ioo (-10:ℝ) 10) :=
    fun s hs => (M1TrianglePlaneChart.plane_template i s hs).symm
  have hc := he.closure (beforeDiagram.smooth.continuous.comp (chart_continuous i))
    (planeChart.continuous.comp (template_continuous beforeTime i))
  rw [closure_Ioo (by norm_num : (-10:ℝ)≠10)] at hc
  exact hc hs
private theorem afterCurve_chart_closed (i : Fin 3) (s : ℝ) (hs : s∈Icc (-10:ℝ) 10) :
    afterCurve ((localArc i).chart s)=planeChart (riiiTemplate afterTime i s) := by
  have he : EqOn (fun s => afterCurve ((localArc i).chart s))
      (fun s => planeChart (riiiTemplate afterTime i s)) (Ioo (-10:ℝ) 10) :=
    fun s hs => afterCurve_chart i s hs
  have hc := he.closure (afterCurve_smooth.continuous.comp (chart_continuous i))
    (planeChart.continuous.comp (template_continuous afterTime i))
  rw [closure_Ioo (by norm_num : (-10:ℝ)≠10)] at hc
  exact hc hs
private theorem closed_collar_abs {s : ℝ} (hs : s∈Icc (-10:ℝ) (-2) ∪ Icc 2 10) : 3/2≤|s| := by
  rcases hs with hs|hs
  · have ha := neg_le_abs s
    linarith [hs.2]
  · exact (by linarith [hs.1] : (3/2:ℝ)≤s).trans (le_abs_self s)
theorem afterCurve_closed_collars (i : Fin 3) (s : ℝ)
    (hs : s∈Icc (-10:ℝ) (-2) ∪ Icc 2 10) :
    afterCurve ((localArc i).chart s)=beforeDiagram.curve ((localArc i).chart s) := by
  have hclosed : s∈Icc (-10:ℝ) 10 := by rcases hs with hs|hs <;> constructor <;> linarith [hs.1,hs.2]
  rw [afterCurve_chart_closed i s hclosed,beforeCurve_chart_closed i s hclosed,
    riii_collar afterTime beforeTime i (closed_collar_abs hs)]
theorem closed_template_collars (i : Fin 3) (s : ℝ)
    (hs : s∈Icc (-10:ℝ) (-2) ∪ Icc 2 10) :
    beforeDiagram.curve ((localArc i).chart s)=planeChart (riiiTemplate beforeTime i s) ∧
    afterCurve ((localArc i).chart s)=planeChart (riiiTemplate afterTime i s) := by
  have hclosed : s∈Icc (-10:ℝ) 10 := by rcases hs with hs|hs <;> constructor <;> linarith [hs.1,hs.2]
  exact ⟨beforeCurve_chart_closed i s hclosed,afterCurve_chart_closed i s hclosed⟩
theorem source_endpoints_excluded (i : Fin 3) (e : Fin 2) :
    20*(e.val:ℝ)-10∉(localArc i).chart.source := by
  rw [(localArc i).source_eq]
  fin_cases e <;> norm_num
private theorem small_template_mem_disk (u : ℝ) (hu : |u|≤1/4) (i : Fin 3) (s : ℝ) (hs : |s|≤3/2) :
    riiiTemplate u i s∈modelDisk := by
  have hssq : s^2≤(3/2:ℝ)^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg s) (by norm_num : (0:ℝ)≤3/2)).mpr hs
  have hc : |cutoff s|≤1 := by rw [abs_of_nonneg (cutoff_nonneg s)]; exact cutoff_le_one s
  have hmul : |u*cutoff s|≤1/4 := by simpa only [abs_mul,mul_one] using mul_le_mul hu hc (abs_nonneg _) (by norm_num : (0:ℝ)≤1/4)
  have hy : |s+u*cutoff s|≤7/4 := (abs_add_le _ _).trans (by linarith)
  have hysq : (s+u*cutoff s)^2≤(7/4:ℝ)^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤7/4)).mpr hy
  fin_cases i <;> norm_num [modelDisk,riiiTemplate]
  all_goals nlinarith
theorem change_in_disk (z : Circle) (hz : beforeDiagram.curve z≠afterCurve z) :
    beforeDiagram.curve z∈planeChart '' modelDisk ∧ afterCurve z∈planeChart '' modelDisk := by
  have hm : z∈(localArc 2).chart.target := by
    by_contra h
    exact hz (afterCurve_off_middle z h).symm
  let s := (localArc 2).chart.symm z
  have hs : s∈Ioo (-10:ℝ) 10 := (localArc 2).source_eq ▸ (localArc 2).chart.map_target hm
  have he : (localArc 2).chart s=z := (localArc 2).chart.right_inv hm
  have hb : beforeDiagram.curve z=planeChart (riiiTemplate beforeTime 2 s) :=
    he ▸ (M1TrianglePlaneChart.plane_template 2 s hs).symm
  have ha : afterCurve z=planeChart (riiiTemplate afterTime 2 s) := he ▸ afterCurve_chart 2 s hs
  have hsmall : |s|<3/2 := by
    by_contra hn
    exact hz (hb.trans ((congrArg planeChart (riii_collar beforeTime afterTime 2 (le_of_not_gt hn))).trans ha.symm))
  exact ⟨⟨riiiTemplate beforeTime 2 s,small_template_mem_disk beforeTime (by norm_num [beforeTime]) 2 s hsmall.le,hb.symm⟩,
    ⟨riiiTemplate afterTime 2 s,small_template_mem_disk afterTime (by norm_num [afterTime]) 2 s hsmall.le,ha.symm⟩⟩
private theorem clockPoint_injOn : InjOn clockPoint (Ioo (0:ℝ) 28) := by
  intro r hr t ht he
  have hh := congrArg (fun z : Circle => 14+28/(2*Real.pi)*Complex.arg ((((clockPoint 14)⁻¹*z : Circle):ℂ))) he
  rw [centeredArg_clock hr,centeredArg_clock ht] at hh
  exact hh

def afterClock : Fin 4 → Fin 2 → ℝ := ![![3/8,53/8],![5/8,51/8],![399/640,11119/640],![4081/640,139/8]]
def afterSource (q : Fin 4) (i : Fin 2) : Circle := clockPoint (afterClock q i)
private theorem afterClock_inside (q : Fin 4) (i : Fin 2) : afterClock q i∈Ioo (0:ℝ) 28 := by
  fin_cases q <;> fin_cases i <;> norm_num [afterClock]
private theorem afterClock_injective : Function.Injective (fun p : Fin 4×Fin 2 => afterClock p.1 p.2) := by
  rintro ⟨q,i⟩ ⟨r,j⟩ he
  fin_cases q <;> fin_cases i <;> fin_cases r <;> fin_cases j
  all_goals norm_num [afterClock] at he
  all_goals rfl
theorem afterSource_injective : Function.Injective (fun p : Fin 4×Fin 2 => afterSource p.1 p.2) := by
  intro a b he
  apply afterClock_injective
  exact clockPoint_injOn (afterClock_inside a.1 a.2) (afterClock_inside b.1 b.2) he
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement
private def templateVelocity (i : Fin 3) (s : ℝ) : Plane :=
  ![![1,0],![0,1],![1,1+afterTime*deriv (fun r => cutoff r) s]] i
private theorem template_hasDerivAt (i : Fin 3) (s : ℝ) :
    HasDerivAt (riiiTemplate afterTime i) (templateVelocity i s) s := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [riiiTemplate,templateVelocity,id_eq] using! hasDerivAt_id s
  · simpa [riiiTemplate,templateVelocity] using! hasDerivAt_const s (0:ℝ)
  · simpa [riiiTemplate,templateVelocity] using! hasDerivAt_const s (0:ℝ)
  · simpa [riiiTemplate,templateVelocity,id_eq] using! hasDerivAt_id s
  · simpa [riiiTemplate,templateVelocity,id_eq] using! hasDerivAt_id s
  · simpa [riiiTemplate,templateVelocity,id_eq,Pi.add_apply] using! (hasDerivAt_id s).add
      ((cutoff_smooth.differentiable (by simp) s).hasDerivAt.const_mul afterTime)
private theorem templateVelocity_ne_zero (i : Fin 3) (s : ℝ) : templateVelocity i s≠0 := by
  intro hz
  fin_cases i
  · have hh := congrFun hz 0; norm_num [templateVelocity] at hh
  · have hh := congrFun hz 1; norm_num [templateVelocity] at hh
  · have hh := congrFun hz 0; norm_num [templateVelocity] at hh
private theorem afterCurve_chart_germ (i : Fin 3) (s : ℝ) (hs : s∈(localArc i).chart.source) :
    (afterCurve ∘ (localArc i).chart) =ᶠ[𝓝 s] (planeChart ∘ riiiTemplate afterTime i) := by
  filter_upwards [(localArc i).chart.open_source.mem_nhds hs] with r hr
  exact afterCurve_chart i r ((localArc i).source_eq ▸ hr)
private theorem afterCurve_regular_chart (i : Fin 3) (s : ℝ) (hs : s∈(localArc i).chart.source) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane) afterCurve ((localArc i).chart s) := by
  have hd := (planeChart.contMDiff.contDiff.differentiable (by simp) (riiiTemplate afterTime i s)).hasFDerivAt.comp_hasDerivAt s (template_hasDerivAt i s)
  have hdn : fderiv ℝ planeChart (riiiTemplate afterTime i s) (templateVelocity i s)≠0 := by
    intro hz
    apply templateVelocity_ne_zero i s
    exact (Diagram.planeDiffeomorph_fderiv_injective planeChart (riiiTemplate afterTime i s)) (hz.trans (map_zero _).symm)
  apply circle_isDiffImmersionAt_of_hasDerivAt_comp
    (afterCurve_smooth.mdifferentiable (by simp) _)
    ((((localArc i).smooth s hs).contMDiffAt ((localArc i).chart.open_source.mem_nhds hs)).mdifferentiableAt (by simp))
    (hd.congr_of_eventuallyEq (afterCurve_chart_germ i s hs)) hdn
theorem afterCurve_regular (z : Circle) : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane) afterCurve z := by
  by_cases hc : ∃i,z∈(localArc i).compactCore
  · obtain ⟨i,s,hs,he⟩ := hc
    rw [←he]
    exact afterCurve_regular_chart i s ((localArc i).core_parameter_mem_source hs)
  · exact (beforeDiagram.regular z).congr (afterCurve_boundary_germ z (fun i hi => hc ⟨i,hi⟩))
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement
private theorem target_clock_bounds (i : Fin 3) (t : ℝ) (ht : t∈Ioo (0:ℝ) 28)
    (hz : clockPoint t∈(localArc i).chart.target) :
    t∈Icc (![9/16,57/16,277/16] i) (![55/16,103/16,283/16] i) := by
  let s := (localArc i).chart.symm (clockPoint t)
  have hs : s∈Ioo (-10:ℝ) 10 := (localArc i).source_eq ▸ (localArc i).chart.map_target hz
  have hclosed : s∈Icc (-10:ℝ) 10 := ⟨hs.1.le,hs.2.le⟩
  have hclock : forwardValue i s=t := clockPoint_injOn (forwardValue_inside i s hclosed) ht
    ((chart_forwardValue i s).symm.trans ((localArc i).chart.right_inv hz))
  rw [←hclock]
  exact forwardValue_closed_bounds i s hclosed
private theorem A_target_excluded (e : Fin 2) (i : Fin 3) : afterSource 0 e∉(localArc i).chart.target := by
  intro hz
  have hb := target_clock_bounds i (afterClock 0 e) (afterClock_inside 0 e) hz
  fin_cases i <;> fin_cases e <;> norm_num [afterClock] at hb
private theorem B_middle_excluded (e : Fin 2) : afterSource 1 e∉(localArc 2).chart.target := by
  intro hz
  have hb := target_clock_bounds 2 (afterClock 1 e) (afterClock_inside 1 e) hz
  fin_cases e <;> norm_num [afterClock] at hb
theorem protected_A (i : Fin 2) : afterCurve (afterSource 0 i)=beforeDiagram.curve (afterSource 0 i) ∧
    beforeDiagram.curve (afterSource 0 i)∉planeChart '' modelDisk := by
  refine ⟨afterCurve_off_middle _ (A_target_excluded i 2),?_⟩
  intro hd
  obtain ⟨j,hj⟩ := M1TrianglePlaneChart.no_other_strands (afterSource 0 i) hd
  exact A_target_excluded i j hj
private def localLabel : Fin 3 → Fin 2 → Fin 3 := ![![0,1],![0,2],![1,2]]
private def localParameter : Fin 3 → Fin 2 → ℝ := ![![0,0],![-1/4,-1/4],![1/4,0]]
private theorem afterSource_positive_chart (q : Fin 3) (e : Fin 2) :
    afterSource q.succ e=(localArc (localLabel q e)).chart (localParameter q e) := by
  fin_cases q <;> fin_cases e
  · exact (chart_samples 0 1).symm
  · exact (chart_samples 1 1).symm
  · exact (chart_samples 0 0).symm
  · exact (chart_samples 2 0).symm
  · exact (chart_samples 1 2).symm
  · exact (chart_samples 2 1).symm
private theorem localParameter_open (q : Fin 3) (e : Fin 2) : localParameter q e∈Ioo (-10:ℝ) 10 := by
  fin_cases q <;> fin_cases e <;> norm_num [localParameter]
private theorem local_pair_curve_eq (q : Fin 3) : afterCurve (afterSource q.succ 0)=afterCurve (afterSource q.succ 1) := by
  rw [afterSource_positive_chart,afterSource_positive_chart,
    afterCurve_chart _ _ (localParameter_open q 0),afterCurve_chart _ _ (localParameter_open q 1)]
  apply congrArg planeChart
  ext d
  fin_cases q <;> fin_cases d <;> norm_num [riiiTemplate,localLabel,localParameter,afterTime,
    cutoff_one (by norm_num : |(-1/4:ℝ)|≤1),cutoff_one (by norm_num : |(1/4:ℝ)|≤1),cutoff_one (by norm_num : |(0:ℝ)|≤1)]
private theorem middle_core_changed (s : ℝ) (hs : |s|≤1) :
    beforeDiagram.curve ((localArc 2).chart s)≠afterCurve ((localArc 2).chart s) := by
  have hopen : s∈Ioo (-10:ℝ) 10 := by have hh:=abs_le.mp hs; constructor <;> linarith [hh.1,hh.2]
  rw [(M1TrianglePlaneChart.plane_template 2 s hopen).symm,afterCurve_chart 2 s hopen]
  intro he
  have hp := congrFun (planeChart.injective he) 1
  norm_num [riiiTemplate,beforeTime,afterTime,cutoff_one hs] at hp
private def retainedLabel (j : Fin 2) : Fin 4 := j.castLE (by decide)
private theorem old_left_source (j : Fin 2) (e : Fin 2) :
    TwoBoxProjection.crossingSource (n:=1) (k:=1) (.inl j) e=afterSource (retainedLabel j) e := by
  fin_cases j <;> fin_cases e
  all_goals unfold TwoBoxProjection.crossingSource afterSource clockPoint
  all_goals congr 1
  all_goals norm_num [TwoBoxProjection.crossingClock,TwoBoxProjection.cellSource,afterClock,retainedLabel]
private theorem old_right_middle_source (j : Fin 2) :
    TwoBoxProjection.crossingSource (n:=1) (k:=1) (.inr j) 1=(localArc 2).chart (sampleParameter j.succ) := by
  rw [chart_samples]
  fin_cases j
  all_goals unfold TwoBoxProjection.crossingSource clockPoint
  all_goals congr 1
  all_goals norm_num [TwoBoxProjection.crossingClock,TwoBoxProjection.cellSource,sampleClock]
private theorem afterCurve_chart_pair (i j : Fin 3) (s t : ℝ)
    (hs : s∈Ioo (-10:ℝ) 10) (ht : t∈Ioo (-10:ℝ) 10)
    (hne : (localArc i).chart s≠(localArc j).chart t)
    (he : afterCurve ((localArc i).chart s)=afterCurve ((localArc j).chart t)) :
    ∃q : Fin 3, ((localArc i).chart s=afterSource q.succ 0 ∧ (localArc j).chart t=afterSource q.succ 1) ∨
      ((localArc i).chart s=afterSource q.succ 1 ∧ (localArc j).chart t=afterSource q.succ 0) := by
  rw [afterCurve_chart i s hs,afterCurve_chart j t ht] at he
  have hm := planeChart.injective he
  fin_cases i <;> fin_cases j
  · have hst : s=t := by simpa [riiiTemplate] using congrFun hm 0
    exact False.elim (hne (congrArg (localArc 0).chart hst))
  · obtain ⟨rfl,rfl⟩ := (riii_zero_one_crossing_iff afterTime s t).mp hm
    exact ⟨0,Or.inl ⟨(afterSource_positive_chart 0 0).symm,(afterSource_positive_chart 0 1).symm⟩⟩
  · obtain ⟨hst,htc⟩ := (riii_zero_two_crossing_iff afterTime s t (by norm_num [afterTime])).mp hm
    subst s
    subst t
    refine ⟨1,Or.inl ?_⟩
    simpa [afterTime,localLabel,localParameter,neg_div] using
      And.intro (afterSource_positive_chart 1 0).symm (afterSource_positive_chart 1 1).symm
  · obtain ⟨rfl,rfl⟩ := (riii_zero_one_crossing_iff afterTime t s).mp hm.symm
    exact ⟨0,Or.inr ⟨(afterSource_positive_chart 0 1).symm,(afterSource_positive_chart 0 0).symm⟩⟩
  · have hst : s=t := by simpa [riiiTemplate] using congrFun hm 1
    exact False.elim (hne (congrArg (localArc 1).chart hst))
  · obtain ⟨rfl,rfl⟩ := (riii_one_two_crossing_iff afterTime s t).mp hm
    exact ⟨2,Or.inl ⟨(afterSource_positive_chart 2 0).symm,(afterSource_positive_chart 2 1).symm⟩⟩
  · obtain ⟨hst,hsc⟩ := (riii_zero_two_crossing_iff afterTime t s (by norm_num [afterTime])).mp hm.symm
    subst t
    subst s
    refine ⟨1,Or.inr ?_⟩
    simpa [afterTime,localLabel,localParameter,neg_div] using
      And.intro (afterSource_positive_chart 1 1).symm (afterSource_positive_chart 1 0).symm
  · obtain ⟨rfl,rfl⟩ := (riii_one_two_crossing_iff afterTime t s).mp hm.symm
    exact ⟨2,Or.inr ⟨(afterSource_positive_chart 2 1).symm,(afterSource_positive_chart 2 0).symm⟩⟩
  · have hst : s=t := by simpa [riiiTemplate] using congrFun hm 0
    exact False.elim (hne (congrArg (localArc 2).chart hst))
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement
private theorem right_second_changed (j : Fin 2) :
    beforeDiagram.curve (TwoBoxProjection.crossingSource (n:=1) (k:=1) (.inr j) 1)≠
      afterCurve (TwoBoxProjection.crossingSource (n:=1) (k:=1) (.inr j) 1) := by
  rw [old_right_middle_source]
  exact middle_core_changed _ (by fin_cases j <;> norm_num [sampleParameter])
private theorem unchanged_pair_classify (x y : Circle) (hne : x≠y)
    (hx : afterCurve x=beforeDiagram.curve x) (hy : afterCurve y=beforeDiagram.curve y)
    (he : afterCurve x=afterCurve y) :
    ∃q : Fin 4,(x=afterSource q 0 ∧ y=afterSource q 1) ∨ (x=afterSource q 1 ∧ y=afterSource q 0) := by
  obtain ⟨q,hq | hq⟩ := (TwoBoxProjection.projectedPlane_double_iff
    (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) x y).mp
      ⟨hne,hx.symm.trans (he.trans hy)⟩
  · cases q with
    | inl j => exact ⟨retainedLabel j,Or.inl ⟨hq.1.trans (old_left_source j 0),hq.2.trans (old_left_source j 1)⟩⟩
    | inr j => exact False.elim (right_second_changed j ((hq.2 ▸ hy).symm))
  · cases q with
    | inl j => exact ⟨retainedLabel j,Or.inr ⟨hq.1.trans (old_left_source j 1),hq.2.trans (old_left_source j 0)⟩⟩
    | inr j => exact False.elim (right_second_changed j ((hq.1 ▸ hx).symm))
private theorem covered_pair_classify (x y : Circle) (hne : x≠y) (he : afterCurve x=afterCurve y)
    (hx : afterCurve x∈planeChart '' modelDisk) :
    ∃q : Fin 4,(x=afterSource q 0 ∧ y=afterSource q 1) ∨ (x=afterSource q 1 ∧ y=afterSource q 0) := by
  have hy : afterCurve y∈planeChart '' modelDisk := he ▸ hx
  obtain ⟨i,s,hs,hxs⟩ := after_no_other x hx
  obtain ⟨j,t,ht,hyt⟩ := after_no_other y hy
  have hlocalne : (localArc i).chart s≠(localArc j).chart t := fun h => hne (hxs.symm.trans (h.trans hyt))
  have hlocaleq : afterCurve ((localArc i).chart s)=afterCurve ((localArc j).chart t) := by rw [hxs,hyt]; exact he
  obtain ⟨q,hq|hq⟩ := afterCurve_chart_pair i j s t hs ht hlocalne hlocaleq
  · exact ⟨q.succ,Or.inl ⟨hxs.symm.trans hq.1,hyt.symm.trans hq.2⟩⟩
  · exact ⟨q.succ,Or.inr ⟨hxs.symm.trans hq.1,hyt.symm.trans hq.2⟩⟩
private theorem retained_pair_eq (j : Fin 2) :
    beforeDiagram.curve (afterSource (retainedLabel j) 0)=beforeDiagram.curve (afterSource (retainedLabel j) 1) := by
  rw [←old_left_source j 0,←old_left_source j 1]
  exact (TwoBoxProjection.projectedPlane_crossingSource (IntegerTwistTangle.decreasingWord 1)
    (IntegerTwistTangle.decreasingWord 1) (.inl j) 0).trans
      (TwoBoxProjection.projectedPlane_crossingSource (IntegerTwistTangle.decreasingWord 1)
        (IntegerTwistTangle.decreasingWord 1) (.inl j) 1).symm
private theorem after_pair_eq (q : Fin 4) : afterCurve (afterSource q 0)=afterCurve (afterSource q 1) := by
  fin_cases q
  · change afterCurve (afterSource 0 0)=afterCurve (afterSource 0 1)
    exact (protected_A 0).1.trans ((retained_pair_eq 0).trans (protected_A 1).1.symm)
  · change afterCurve (afterSource 1 0)=afterCurve (afterSource 1 1)
    exact (afterCurve_off_middle _ (B_middle_excluded 0)).trans
      ((retained_pair_eq 1).trans (afterCurve_off_middle _ (B_middle_excluded 1)).symm)
  · exact local_pair_curve_eq 1
  · exact local_pair_curve_eq 2
private theorem afterSource_ne (q : Fin 4) : afterSource q 0≠afterSource q 1 := by
  intro he
  have hi : (q,(0:Fin 2))=(q,1) := afterSource_injective he
  have hh := congrArg Prod.snd hi
  norm_num at hh
theorem afterCurve_double_iff (x y : Circle) (hne : x≠y) : afterCurve x=afterCurve y ↔
    ∃q : Fin 4,(x=afterSource q 0 ∧ y=afterSource q 1) ∨ (x=afterSource q 1 ∧ y=afterSource q 0) := by
  constructor
  · intro he
    by_cases hx : afterCurve x=beforeDiagram.curve x
    · by_cases hy : afterCurve y=beforeDiagram.curve y
      · exact unchanged_pair_classify x y hne hx hy he
      · apply covered_pair_classify x y hne he
        rw [he]
        exact (change_in_disk y (fun h => hy h.symm)).2
    · exact covered_pair_classify x y hne he (change_in_disk x (fun h => hx h.symm)).2
  · rintro ⟨q,hq|hq⟩
    · rw [hq.1,hq.2]; exact after_pair_eq q
    · rw [hq.1,hq.2]; exact (after_pair_eq q).symm

def afterDouble (q : Fin 4) : OrderedDouble afterCurve :=
  ⟨(afterSource q 0,afterSource q 1),afterSource_ne q,after_pair_eq q⟩
def afterDoubleMap (p : Fin 4×Bool) : OrderedDouble afterCurve :=
  if p.2 then swapDouble (afterDouble p.1) else afterDouble p.1
private theorem afterDoubleMap_fst_injective :
    Function.Injective (fun p : Fin 4×Bool => (afterDoubleMap p).val.1) := by
  rintro ⟨q,a⟩ ⟨r,b⟩ he
  cases a <;> cases b
  · have hi : (q,(0:Fin 2))=(r,0) := afterSource_injective he
    exact Prod.ext (congrArg (fun p : Fin 4×Fin 2 => p.1) hi) rfl
  · have hi : (q,(0:Fin 2))=(r,1) := afterSource_injective he
    have hh := congrArg Prod.snd hi
    norm_num at hh
  · have hi : (q,(1:Fin 2))=(r,0) := afterSource_injective he
    have hh := congrArg Prod.snd hi
    norm_num at hh
  · have hi : (q,(1:Fin 2))=(r,1) := afterSource_injective he
    exact Prod.ext (congrArg (fun p : Fin 4×Fin 2 => p.1) hi) rfl
private theorem afterDoubleMap_injective : Function.Injective afterDoubleMap := by
  intro a b he
  exact afterDoubleMap_fst_injective (congrArg (fun c : OrderedDouble afterCurve => c.val.1) he)
private theorem afterDoubleMap_surjective : Function.Surjective afterDoubleMap := by
  intro c
  obtain ⟨q,hq|hq⟩ := (afterCurve_double_iff c.val.1 c.val.2 c.property.1).mp c.property.2
  · exact ⟨(q,false),Subtype.ext (Prod.ext hq.1.symm hq.2.symm)⟩
  · exact ⟨(q,true),Subtype.ext (Prod.ext hq.1.symm hq.2.symm)⟩
def afterDoubleEquiv : (Fin 4×Bool) ≃ OrderedDouble afterCurve :=
  Equiv.ofBijective afterDoubleMap ⟨afterDoubleMap_injective,afterDoubleMap_surjective⟩
theorem afterCurve_finite_double : (orderedDouble afterCurve).Finite := by
  have he : orderedDouble afterCurve=range (fun p : Fin 4×Bool => (afterDoubleMap p).val) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq⟩ := afterDoubleMap_surjective ⟨p,hp⟩
      exact ⟨q,congrArg Subtype.val hq⟩
    · rintro ⟨q,rfl⟩
      exact (afterDoubleMap q).property
  rw [he]
  exact Set.finite_range _
private theorem orderedDouble_fst_injective :
    Function.Injective (fun c : OrderedDouble afterCurve => c.val.1) := by
  intro c d he
  obtain ⟨a,rfl⟩ := afterDoubleMap_surjective c
  obtain ⟨b,rfl⟩ := afterDoubleMap_surjective d
  exact congrArg afterDoubleMap (afterDoubleMap_fst_injective he)
theorem afterCurve_noTriple (x y z : Circle) (hxy : afterCurve x=afterCurve y) (hxz : afterCurve x=afterCurve z) :
    x=y ∨ x=z ∨ y=z := by
  by_cases h1 : x=y
  · exact Or.inl h1
  by_cases h2 : x=z
  · exact Or.inr (Or.inl h2)
  let c : OrderedDouble afterCurve := ⟨(x,y),h1,hxy⟩
  let d : OrderedDouble afterCurve := ⟨(x,z),h2,hxz⟩
  have he : c=d := orderedDouble_fst_injective rfl
  exact Or.inr (Or.inr (congrArg (fun a : OrderedDouble afterCurve => a.val.2) he))
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement
private theorem afterCurve_off_middle_core (z : Circle) (hz : z∉(localArc 2).compactCore) :
    afterCurve z=beforeDiagram.curve z := by
  have hsum : ∑i : Fin 3,(localArc i).extendFamily (correction i) (0,z)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    fin_cases i
    · unfold SourceArc.extendFamily
      split_ifs <;> simp [correction_zero_horizontal]
    · unfold SourceArc.extendFamily
      split_ifs <;> simp [correction_zero_vertical]
    · exact (localArc 2).extendFamily_eq_zero_off_core (correction 2) (correction_gluing_zero 2) 0 z hz
  simp only [afterCurve,patchFamily,hsum,add_zero]
private theorem afterCurve_middle_exterior_germ (z : Circle) (hz : z∉(localArc 2).compactCore) :
    afterCurve =ᶠ[𝓝 z] beforeDiagram.curve := by
  filter_upwards [(localArc 2).compactCore_isCompact.isClosed.isOpen_compl.mem_nhds hz] with y hy
  exact afterCurve_off_middle_core y hy
private theorem angularTangent_middle_exterior (z : Circle) (hz : z∉(localArc 2).compactCore) :
    angularTangent afterCurve z=angularTangent beforeDiagram.curve z := by
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous (fun s : ℝ => z*Circle.exp s) := continuous_const.mul Circle.exp.continuous
  have hm : (localArc 2).compactCoreᶜ∈𝓝 (z*Circle.exp 0) := by
    rw [Circle.exp_zero,mul_one]
    exact (localArc 2).compactCore_isCompact.isClosed.isOpen_compl.mem_nhds hz
  filter_upwards [hc.continuousAt.eventually hm] with r hr
  exact afterCurve_off_middle_core (z*Circle.exp r) hr
private def forwardSlope (i : Fin 3) (s : ℝ) : ℝ :=
  ![forwardDensity 0 s,forwardDensity 0 (-s),forwardDensity 1 s] i
private theorem forwardSlope_pos (i : Fin 3) (s : ℝ) : 0<forwardSlope i s := by
  fin_cases i
  · exact forwardDensity_pos 0 s
  · exact forwardDensity_pos 0 (-s)
  · exact forwardDensity_pos 1 s
private theorem forwardValue_hasDerivAt (i : Fin 3) (s : ℝ) : HasDerivAt (forwardValue i) (forwardSlope i s) s := by
  fin_cases i
  · change HasDerivAt (fun r : ℝ => 5/8+RegularArcClock.speedClock (forwardDensity 0) 0 r) (forwardDensity 0 s) s
    exact
      (RegularArcClock.speedClock_hasDerivAt (forwardDensity 0) (forwardDensity_smooth 0).continuous 0 s).const_add (5/8)
  · have hn : HasDerivAt (fun r : ℝ => -r) (-1) s := by simpa only [id_eq] using! (hasDerivAt_id s).neg
    have hd := (RegularArcClock.speedClock_hasDerivAt (forwardDensity 0) (forwardDensity_smooth 0).continuous 0 (-s)).scomp s hn
    simpa [forwardValue,forwardSlope,smul_eq_mul] using! (hd.const_add (5/8)).const_sub 7
  · change HasDerivAt (fun r : ℝ => 139/8+RegularArcClock.speedClock (forwardDensity 1) 0 r) (forwardDensity 1 s) s
    exact
      (RegularArcClock.speedClock_hasDerivAt (forwardDensity 1) (forwardDensity_smooth 1).continuous 0 s).const_add (139/8)
private def chartAngularRate (i : Fin 3) (s : ℝ) : ℝ := 2*Real.pi/28*forwardSlope i s
private theorem chartAngularRate_pos (i : Fin 3) (s : ℝ) : 0<chartAngularRate i s := by
  unfold chartAngularRate
  exact mul_pos (by positivity) (forwardSlope_pos i s)
private theorem chart_angle_identity (i : Fin 3) (s r : ℝ) :
    (localArc i).chart s*Circle.exp (2*Real.pi/28*(forwardValue i r-forwardValue i s))=(localArc i).chart r := by
  rw [chart_forwardValue,chart_forwardValue]
  unfold clockPoint
  rw [←Circle.exp_add]
  congr 1
  ring
private theorem chart_composite_hasDerivAt (i : Fin 3) (s : ℝ) :
    HasDerivAt (afterCurve ∘ (localArc i).chart)
      (chartAngularRate i s • angularTangent afterCurve ((localArc i).chart s)) s := by
  have ht := ((forwardValue_hasDerivAt i s).sub_const (forwardValue i s)).const_mul (2*Real.pi/28)
  have hd := (DiagramStability.angular_hasDerivAt afterCurve_smooth ((localArc i).chart s)).scomp_of_eq s ht (by simp)
  convert! hd using 1
  funext r
  exact congrArg afterCurve (chart_angle_identity i s r).symm
private theorem angularTangent_chart (i : Fin 3) (s : ℝ) (hs : s∈Ioo (-10:ℝ) 10) :
    angularTangent afterCurve ((localArc i).chart s)=
      (chartAngularRate i s)⁻¹ • fderiv ℝ planeChart (riiiTemplate afterTime i s) (templateVelocity i s) := by
  have hsrc : s∈(localArc i).chart.source := (localArc i).source_eq.symm ▸ hs
  have hd := (planeChart.contMDiff.contDiff.differentiable (by simp) (riiiTemplate afterTime i s)).hasFDerivAt.comp_hasDerivAt s (template_hasDerivAt i s)
  have he := (chart_composite_hasDerivAt i s).unique (hd.congr_of_eventuallyEq (afterCurve_chart_germ i s hsrc))
  have hrate : chartAngularRate i s≠0 := (chartAngularRate_pos i s).ne'
  calc
    angularTangent afterCurve ((localArc i).chart s)=(chartAngularRate i s)⁻¹ •
      (chartAngularRate i s • angularTangent afterCurve ((localArc i).chart s)) := by rw [smul_smul,inv_mul_cancel₀ hrate,one_smul]
    _=(chartAngularRate i s)⁻¹ • fderiv ℝ planeChart (riiiTemplate afterTime i s) (templateVelocity i s) := congrArg (fun v : Plane => (chartAngularRate i s)⁻¹ • v) he
private theorem cutoff_deriv_zero (s : ℝ) (hs : |s|<1) : deriv (fun r : ℝ => cutoff r) s=0 := by
  have hab := abs_lt.mp hs
  have he : (fun r : ℝ => cutoff r) =ᶠ[𝓝 s] (fun _ => (1:ℝ)) := by
    filter_upwards [Ioo_mem_nhds hab.1 hab.2] with r hr
    exact cutoff_one (abs_le.mpr ⟨hr.1.le,hr.2.le⟩)
  simpa only [deriv_const] using he.deriv_eq
private theorem independent_of_det_ne_zero (a b : Plane) (hn : TwoBoxProjection.det2 a b≠0) :
    LinearIndependent ℝ ![a,b] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro hb
    change b=0 at hb
    exact hn (by simp [TwoBoxProjection.det2,hb])
  · intro r hr
    have h0 := congrFun hr 0
    have h1 := congrFun hr 1
    change r*b 0=a 0 at h0
    change r*b 1=a 1 at h1
    apply hn
    unfold TwoBoxProjection.det2
    rw [←h0,←h1]
    ring
private theorem model_pair_transverse (q : Fin 3) :
    LinearIndependent ℝ ![templateVelocity (localLabel q 0) (localParameter q 0),
      templateVelocity (localLabel q 1) (localParameter q 1)] := by
  have h0 := cutoff_deriv_zero (localParameter q 0) (by fin_cases q <;> norm_num [localParameter])
  have h1 := cutoff_deriv_zero (localParameter q 1) (by fin_cases q <;> norm_num [localParameter])
  apply independent_of_det_ne_zero
  simp only [templateVelocity,h0,h1,mul_zero,add_zero]
  fin_cases q <;> norm_num [TwoBoxProjection.det2,localLabel,localParameter]
private theorem model_pair_eq (q : Fin 3) :
    riiiTemplate afterTime (localLabel q 0) (localParameter q 0)=
      riiiTemplate afterTime (localLabel q 1) (localParameter q 1) := by
  have he : afterCurve ((localArc (localLabel q 0)).chart (localParameter q 0))=
      afterCurve ((localArc (localLabel q 1)).chart (localParameter q 1)) :=
    (congrArg afterCurve (afterSource_positive_chart q 0)).symm.trans
      ((local_pair_curve_eq q).trans (congrArg afterCurve (afterSource_positive_chart q 1)))
  exact planeChart.injective ((afterCurve_chart _ _ (localParameter_open q 0)).symm.trans
    (he.trans (afterCurve_chart _ _ (localParameter_open q 1))))
private theorem local_pair_transverse (q : Fin 3) :
    LinearIndependent ℝ ![angularTangent afterCurve (afterSource q.succ 0),angularTangent afterCurve (afterSource q.succ 1)] := by
  let L := fderiv ℝ planeChart (riiiTemplate afterTime (localLabel q 0) (localParameter q 0))
  have hm := (model_pair_transverse q).map' L.toLinearMap
    (LinearMap.ker_eq_bot.mpr (Diagram.planeDiffeomorph_fderiv_injective planeChart _))
  have hli : LinearIndependent ℝ ![L (templateVelocity (localLabel q 0) (localParameter q 0)),
      L (templateVelocity (localLabel q 1) (localParameter q 1))] := by
    convert hm using 1
    funext e
    fin_cases e <;> rfl
  have h0 : IsUnit ((chartAngularRate (localLabel q 0) (localParameter q 0))⁻¹) :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (chartAngularRate_pos _ _).ne')
  have h1 : IsUnit ((chartAngularRate (localLabel q 1) (localParameter q 1))⁻¹) :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (chartAngularRate_pos _ _).ne')
  rw [afterSource_positive_chart,afterSource_positive_chart,
    angularTangent_chart _ _ (localParameter_open q 0),angularTangent_chart _ _ (localParameter_open q 1),←model_pair_eq q]
  exact (LinearIndependent.pair_smul_smul_iff h0 h1).mpr hli
private theorem retained_pair_transverse (j : Fin 2) :
    LinearIndependent ℝ ![angularTangent afterCurve (afterSource (retainedLabel j) 0),
      angularTangent afterCurve (afterSource (retainedLabel j) 1)] := by
  have hx (e : Fin 2) : afterSource (retainedLabel j) e∉(localArc 2).compactCore := by
    intro hc
    have ht := (localArc 2).compactCore_subset_target hc
    fin_cases j
    · exact A_target_excluded e 2 ht
    · exact B_middle_excluded e ht
  rw [angularTangent_middle_exterior _ (hx 0),angularTangent_middle_exterior _ (hx 1),
    ←old_left_source j 0,←old_left_source j 1]
  exact beforeDiagram.transverse (TwoBoxProjection.crossingDouble (IntegerTwistTangle.decreasingWord 1)
    (IntegerTwistTangle.decreasingWord 1) (.inl j))
private theorem after_pair_transverse (q : Fin 4) :
    LinearIndependent ℝ ![angularTangent afterCurve (afterSource q 0),angularTangent afterCurve (afterSource q 1)] := by
  fin_cases q
  · exact retained_pair_transverse 0
  · exact retained_pair_transverse 1
  · exact local_pair_transverse 1
  · exact local_pair_transverse 2
theorem afterCurve_transverse (c : OrderedDouble afterCurve) :
    LinearIndependent ℝ ![angularTangent afterCurve c.val.1,angularTangent afterCurve c.val.2] := by
  obtain ⟨⟨q,b⟩,rfl⟩ := afterDoubleMap_surjective c
  cases b
  · exact after_pair_transverse q
  · exact LinearIndependent.pair_symm_iff.mpr (after_pair_transverse q)
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement

def triangleRank : Equiv.Perm (Fin 3) where
  toFun i := ![2,0,1] i
  invFun i := ![1,2,0] i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
theorem triangleRank_apply (i : Fin 3) : triangleRank i=![2,0,1] i := rfl
private def afterLabel : Fin 4 → Bool := ![false,true,true,false]
private theorem afterDoubleMap_swap (p : Fin 4×Bool) :
    swapDouble (afterDoubleMap p)=afterDoubleMap (p.1,!p.2) := by
  rcases p with ⟨q,b⟩
  cases b <;> simp [afterDoubleMap]
def afterOver (c : OrderedDouble afterCurve) : Bool :=
  if (afterDoubleEquiv.symm c).2 then !(afterLabel (afterDoubleEquiv.symm c).1)
    else afterLabel (afterDoubleEquiv.symm c).1
private theorem afterOver_map (p : Fin 4×Bool) :
    afterOver (afterDoubleMap p)=if p.2 then !(afterLabel p.1) else afterLabel p.1 := by
  change (if (afterDoubleEquiv.symm (afterDoubleEquiv p)).2 then
    !(afterLabel (afterDoubleEquiv.symm (afterDoubleEquiv p)).1)
    else afterLabel (afterDoubleEquiv.symm (afterDoubleEquiv p)).1)=_
  rw [afterDoubleEquiv.symm_apply_apply]
theorem afterOver_swap (c : OrderedDouble afterCurve) : afterOver (swapDouble c)=!afterOver c := by
  obtain ⟨⟨q,b⟩,rfl⟩ := afterDoubleMap_surjective c
  rw [afterDoubleMap_swap,afterOver_map,afterOver_map]
  cases b <;> simp

def afterDiagram : Diagram where
  curve := afterCurve
  smooth := afterCurve_smooth
  regular := afterCurve_regular
  finite_double := afterCurve_finite_double
  noTriple := afterCurve_noTriple
  transverse := afterCurve_transverse
  «over» := afterOver
  over_swap := afterOver_swap
theorem afterDiagram_curve : afterDiagram.curve=afterCurve := rfl
theorem afterOver_label (q : Fin 4) : afterDiagram.over (afterDouble q)=![false,true,true,false] q :=
  afterOver_map (q,false)
private theorem chart_index_eq (i j : Fin 3) (s t : ℝ)
    (hs : s∈Ioo (-10:ℝ) 10) (ht : t∈Ioo (-10:ℝ) 10)
    (he : (localArc i).chart s=(localArc j).chart t) : i=j := by
  by_contra hij
  have hi := (localArc i).chart.map_source ((localArc i).source_eq.symm ▸ hs)
  have hj := (localArc j).chart.map_source ((localArc j).source_eq.symm ▸ ht)
  exact Set.disjoint_left.mp (M1TrianglePlaneChart.arc_disjoint i j hij) hi (he.symm ▸ hj)
private theorem A_no_chart (i : Fin 3) (s : ℝ) (hs : s∈Ioo (-10:ℝ) 10) (e : Fin 2)
    (he : afterSource 0 e=(localArc i).chart s) : False :=
  A_target_excluded e i (he.symm ▸ (localArc i).chart.map_source ((localArc i).source_eq.symm ▸ hs))
private theorem after_local_over_positive (q : Fin 3) (b : Bool) (i j : Fin 3) (s t : ℝ)
    (hs : s∈Ioo (-10:ℝ) 10) (ht : t∈Ioo (-10:ℝ) 10)
    (hc : (afterDoubleMap (q.succ,b)).val=((localArc i).chart s,(localArc j).chart t)) :
    afterOver (afterDoubleMap (q.succ,b))=riiiOver triangleRank i s j t := by
  cases b
  · have hx : afterSource q.succ 0=(localArc i).chart s := congrArg Prod.fst hc
    have hy : afterSource q.succ 1=(localArc j).chart t := congrArg Prod.snd hc
    have hi := chart_index_eq i (localLabel q 0) s (localParameter q 0) hs (localParameter_open q 0)
      (hx.symm.trans (afterSource_positive_chart q 0))
    have hj := chart_index_eq j (localLabel q 1) t (localParameter q 1) ht (localParameter_open q 1)
      (hy.symm.trans (afterSource_positive_chart q 1))
    rw [afterOver_map,hi,hj]
    fin_cases q <;> norm_num [afterLabel,riiiOver,triangleRank,localLabel]
  · have hx : afterSource q.succ 1=(localArc i).chart s := congrArg Prod.fst hc
    have hy : afterSource q.succ 0=(localArc j).chart t := congrArg Prod.snd hc
    have hi := chart_index_eq i (localLabel q 1) s (localParameter q 1) hs (localParameter_open q 1)
      (hx.symm.trans (afterSource_positive_chart q 1))
    have hj := chart_index_eq j (localLabel q 0) t (localParameter q 0) ht (localParameter_open q 0)
      (hy.symm.trans (afterSource_positive_chart q 0))
    rw [afterOver_map,hi,hj]
    fin_cases q <;> norm_num [afterLabel,riiiOver,triangleRank,localLabel]
theorem after_local_over (i j : Fin 3) (s t : ℝ) (hs : s∈Ioo (-10:ℝ) 10) (ht : t∈Ioo (-10:ℝ) 10)
    (c : OrderedDouble afterDiagram.curve) (hc : c.val=((localArc i).chart s,(localArc j).chart t)) :
    afterDiagram.over c=riiiOver triangleRank i s j t := by
  change afterOver c=_
  obtain ⟨⟨q,b⟩,rfl⟩ := afterDoubleMap_surjective c
  fin_cases q
  · change (afterDoubleMap (0,b)).val=((localArc i).chart s,(localArc j).chart t) at hc
    cases b
    · exact False.elim (A_no_chart i s hs 0 (congrArg Prod.fst hc))
    · exact False.elim (A_no_chart i s hs 1 (congrArg Prod.fst hc))
  · exact after_local_over_positive 0 b i j s t hs ht hc
  · exact after_local_over_positive 1 b i j s t hs ht hc
  · exact after_local_over_positive 2 b i j s t hs ht hc
private abbrev oldDouble (q : TwoBoxProjection.CrossingIndex 1 1) : OrderedDouble beforeDiagram.curve :=
  TwoBoxProjection.crossingDouble (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) q
private def oldLocalCrossing : Fin 3 → TwoBoxProjection.CrossingIndex 1 1 := ![.inl 1,.inr 1,.inr 0]
private def oldLocalParameter : Fin 3 → Fin 2 → ℝ := ![![0,0],![1/4,1/4],![-1/4,0]]
private theorem oldLocalParameter_open (q : Fin 3) (e : Fin 2) : oldLocalParameter q e∈Ioo (-10:ℝ) 10 := by
  fin_cases q <;> fin_cases e <;> norm_num [oldLocalParameter]
private theorem oldLocalSource_chart (q : Fin 3) (e : Fin 2) :
    TwoBoxProjection.crossingSource (oldLocalCrossing q) e=
      (localArc (localLabel q e)).chart (oldLocalParameter q e) := by
  fin_cases q <;> fin_cases e
  · exact (old_left_source 1 0).trans (afterSource_positive_chart 0 0)
  · exact (old_left_source 1 1).trans (afterSource_positive_chart 0 1)
  · change TwoBoxProjection.crossingSource (n:=1) (k:=1) (.inr 1) 0=(localArc 0).chart (sampleParameter 2)
    rw [chart_samples]
    unfold TwoBoxProjection.crossingSource clockPoint
    congr 1
    norm_num [TwoBoxProjection.crossingClock,TwoBoxProjection.cellSource,sampleClock]
  · exact old_right_middle_source 1
  · change TwoBoxProjection.crossingSource (n:=1) (k:=1) (.inr 0) 0=(localArc 1).chart (sampleParameter 0)
    rw [chart_samples]
    unfold TwoBoxProjection.crossingSource clockPoint
    congr 1
    norm_num [TwoBoxProjection.crossingClock,TwoBoxProjection.cellSource,sampleClock]
  · exact old_right_middle_source 0
private theorem oldCrossing_local_or_A (q : TwoBoxProjection.CrossingIndex 1 1) :
    q=.inl 0 ∨ ∃r : Fin 3,q=oldLocalCrossing r := by
  cases q with
  | inl j =>
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨0,rfl⟩
  | inr j =>
    fin_cases j
    · exact Or.inr ⟨2,rfl⟩
    · exact Or.inr ⟨1,rfl⟩
private theorem old_left_over (j : Fin 2) : beforeDiagram.over (oldDouble (.inl j))=![false,true] j := by
  change TwoBoxProjection.physicalOver (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1)
    (TwoBoxProjection.crossingDouble (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) (.inl j))=_
  rw [TwoBoxProjection.over_crossingDouble]
  fin_cases j <;> norm_num [TwoBoxProjection.crossingHeight,TwoBoxProjection.cellHeight,TwoBoxProjection.prefixFactor,
    TwoBoxProjection.prefixCount,IntegerTwistTangle.decreasingWord,IntegerTwistTangle.constantWord,
    IntegerTwistTangle.HalfTurn.count,IntegerTwistTangle.HalfTurn.coefficient,Fin.sum_univ_two,Real.cos_neg]
private theorem old_local_over (q : Fin 3) : beforeDiagram.over (oldDouble (oldLocalCrossing q))=![true,true,false] q := by
  change TwoBoxProjection.physicalOver (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1)
    (TwoBoxProjection.crossingDouble (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) (oldLocalCrossing q))=_
  rw [TwoBoxProjection.over_crossingDouble]
  fin_cases q <;> norm_num [oldLocalCrossing,TwoBoxProjection.crossingHeight,TwoBoxProjection.cellHeight,TwoBoxProjection.prefixFactor,
    TwoBoxProjection.prefixCount,IntegerTwistTangle.decreasingWord,IntegerTwistTangle.constantWord,
    IntegerTwistTangle.HalfTurn.count,IntegerTwistTangle.HalfTurn.coefficient,Fin.sum_univ_two,Real.cos_neg]
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement
private def oldLocalDoubleMap (r : Fin 3) (b : Bool) : OrderedDouble beforeDiagram.curve :=
  if b then swapDouble (oldDouble (oldLocalCrossing r)) else oldDouble (oldLocalCrossing r)
private theorem old_local_over_map (r : Fin 3) (b : Bool) :
    beforeDiagram.over (oldLocalDoubleMap r b)=if b then !(![true,true,false] r) else ![true,true,false] r := by
  cases b
  · exact old_local_over r
  · exact (beforeDiagram.over_swap _).trans (congrArg Bool.not (old_local_over r))
private theorem before_local_over_positive (q : Fin 3) (b : Bool) (i j : Fin 3) (s t : ℝ)
    (hs : s∈Ioo (-10:ℝ) 10) (ht : t∈Ioo (-10:ℝ) 10)
    (hc : (oldLocalDoubleMap q b).val=((localArc i).chart s,(localArc j).chart t)) :
    beforeDiagram.over (oldLocalDoubleMap q b)=riiiOver triangleRank i s j t := by
  cases b
  · have hx : TwoBoxProjection.crossingSource (oldLocalCrossing q) 0=(localArc i).chart s := congrArg Prod.fst hc
    have hy : TwoBoxProjection.crossingSource (oldLocalCrossing q) 1=(localArc j).chart t := congrArg Prod.snd hc
    have hi := chart_index_eq i (localLabel q 0) s (oldLocalParameter q 0) hs (oldLocalParameter_open q 0)
      (hx.symm.trans (oldLocalSource_chart q 0))
    have hj := chart_index_eq j (localLabel q 1) t (oldLocalParameter q 1) ht (oldLocalParameter_open q 1)
      (hy.symm.trans (oldLocalSource_chart q 1))
    rw [old_local_over_map,hi,hj]
    fin_cases q <;> norm_num [riiiOver,triangleRank,localLabel]
  · have hx : TwoBoxProjection.crossingSource (oldLocalCrossing q) 1=(localArc i).chart s := congrArg Prod.fst hc
    have hy : TwoBoxProjection.crossingSource (oldLocalCrossing q) 0=(localArc j).chart t := congrArg Prod.snd hc
    have hi := chart_index_eq i (localLabel q 1) s (oldLocalParameter q 1) hs (oldLocalParameter_open q 1)
      (hx.symm.trans (oldLocalSource_chart q 1))
    have hj := chart_index_eq j (localLabel q 0) t (oldLocalParameter q 0) ht (oldLocalParameter_open q 0)
      (hy.symm.trans (oldLocalSource_chart q 0))
    rw [old_local_over_map,hi,hj]
    fin_cases q <;> norm_num [riiiOver,triangleRank,localLabel]
theorem before_local_over (i j : Fin 3) (s t : ℝ) (hs : s∈Ioo (-10:ℝ) 10) (ht : t∈Ioo (-10:ℝ) 10)
    (c : OrderedDouble beforeDiagram.curve) (hc : c.val=((localArc i).chart s,(localArc j).chart t)) :
    beforeDiagram.over c=riiiOver triangleRank i s j t := by
  obtain ⟨q,hq|hq⟩ := TwoBoxProjection.orderedDouble_classify
    (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) c
  · rcases oldCrossing_local_or_A q with rfl|⟨r,rfl⟩
    · subst c
      have hx : TwoBoxProjection.crossingSource (n:=1) (k:=1) (.inl 0) 0=(localArc i).chart s := congrArg Prod.fst hc
      exact False.elim (A_no_chart i s hs 0 ((old_left_source 0 0).symm.trans hx))
    · subst c
      exact before_local_over_positive r false i j s t hs ht hc
  · rcases oldCrossing_local_or_A q with rfl|⟨r,rfl⟩
    · subst c
      have hx : TwoBoxProjection.crossingSource (n:=1) (k:=1) (.inl 0) 1=(localArc i).chart s := congrArg Prod.fst hc
      exact False.elim (A_no_chart i s hs 1 ((old_left_source 0 1).symm.trans hx))
    · subst c
      exact before_local_over_positive r true i j s t hs ht hc
private theorem oldLocalSource_disk (q : Fin 3) (e : Fin 2) :
    beforeDiagram.curve (TwoBoxProjection.crossingSource (oldLocalCrossing q) e)∈planeChart '' modelDisk := by
  have hcurve : beforeDiagram.curve (TwoBoxProjection.crossingSource (oldLocalCrossing q) e)=
      planeChart (riiiTemplate beforeTime (localLabel q e) (oldLocalParameter q e)) :=
    (congrArg beforeDiagram.curve (oldLocalSource_chart q e)).trans
      (M1TrianglePlaneChart.plane_template _ _ (oldLocalParameter_open q e)).symm
  refine ⟨riiiTemplate beforeTime (localLabel q e) (oldLocalParameter q e),?_,hcurve.symm⟩
  exact small_template_mem_disk beforeTime (by norm_num [beforeTime]) _ _
    (by fin_cases q <;> fin_cases e <;> norm_num [oldLocalParameter])
theorem exterior_over (c : OrderedDouble beforeDiagram.curve) (d : OrderedDouble afterDiagram.curve)
    (hcd : c.val=d.val) (hout : beforeDiagram.curve c.val.1∉planeChart '' modelDisk) :
    beforeDiagram.over c=afterDiagram.over d := by
  obtain ⟨q,hq|hq⟩ := TwoBoxProjection.orderedDouble_classify
    (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) c
  · rcases oldCrossing_local_or_A q with rfl|⟨r,rfl⟩
    · subst c
      have hd : d=afterDouble 0 := Subtype.ext (hcd.symm.trans
        (Prod.ext (old_left_source 0 0) (old_left_source 0 1)))
      rw [hd]
      exact (old_left_over 0).trans (afterOver_label 0).symm
    · subst c
      exact False.elim (hout (oldLocalSource_disk r 0))
  · rcases oldCrossing_local_or_A q with rfl|⟨r,rfl⟩
    · subst c
      have hd : d=swapDouble (afterDouble 0) := Subtype.ext (hcd.symm.trans
        (Prod.ext (old_left_source 0 1) (old_left_source 0 0)))
      rw [hd,beforeDiagram.over_swap,afterDiagram.over_swap]
      exact congrArg Bool.not ((old_left_over 0).trans (afterOver_label 0).symm)
    · subst c
      exact False.elim (hout (oldLocalSource_disk r 1))

def replacement : LocalTangleReplacement 3 (riiiTemplate beforeTime) (riiiTemplate afterTime)
    (riiiOver triangleRank) beforeDiagram afterDiagram where
  planeChart := planeChart
  arcs := localArc
  disjoint_arcs := M1TrianglePlaneChart.arc_disjoint
  before_eq i s hs := (M1TrianglePlaneChart.plane_template i s hs).symm
  after_eq := afterCurve_chart
  no_other_strands z hz := by
    rcases hz with hz|hz
    · obtain ⟨i,hi⟩ := M1TrianglePlaneChart.no_other_strands z hz
      exact (covered_iff_target z).mpr ⟨i,hi⟩
    · exact after_no_other z hz
  exterior_eq := exterior_eq
  change_in_disk := change_in_disk
  exterior_over := exterior_over
  before_over := before_local_over
  after_over := after_local_over
theorem actual_III : Reidemeister.III beforeDiagram afterDiagram := ⟨triangleRank,⟨replacement⟩⟩
theorem actual_freeStep : FreeStep beforeDiagram afterDiagram := FreeStep.riii actual_III
theorem actual_freeEquiv : FreeEquiv beforeDiagram afterDiagram := actual_freeStep.freeEquiv
theorem after_orderedDouble_card : Nat.card (OrderedDouble afterDiagram.curve)=8 := by
  change Nat.card (OrderedDouble afterCurve)=8
  rw [←Nat.card_congr afterDoubleEquiv]
  simp
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement
private theorem clockPoint_eq_period (r t : ℝ) : clockPoint r=clockPoint t ↔ ∃a : ℤ,r=t+28*(a:ℝ) := by
  unfold clockPoint
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨a,ha⟩
    have hf : (2*Real.pi/28:ℝ)≠0 := by positivity
    have he : (2*Real.pi/28)*(r-(t+28*(a:ℝ)))=0 := by
      calc
        _=2*Real.pi/28*r-(2*Real.pi/28*t+(a:ℝ)*(2*Real.pi)) := by ring
        _=0 := sub_eq_zero.mpr ha
    exact ⟨a,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hf)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,by ring⟩
theorem after_original_clock_double_iff (r t : ℝ) : (clockPoint r,clockPoint t)∈orderedDouble afterCurve ↔
    ∃q : Fin 4,(∃a b : ℤ,r=afterClock q 0+28*(a:ℝ) ∧ t=afterClock q 1+28*(b:ℝ)) ∨
      (∃a b : ℤ,r=afterClock q 1+28*(a:ℝ) ∧ t=afterClock q 0+28*(b:ℝ)) := by
  constructor
  · intro hp
    obtain ⟨q,hq|hq⟩ := (afterCurve_double_iff _ _ hp.1).mp hp.2
    · obtain ⟨a,ha⟩ := (clockPoint_eq_period r (afterClock q 0)).mp hq.1
      obtain ⟨b,hb⟩ := (clockPoint_eq_period t (afterClock q 1)).mp hq.2
      exact ⟨q,Or.inl ⟨a,b,ha,hb⟩⟩
    · obtain ⟨a,ha⟩ := (clockPoint_eq_period r (afterClock q 1)).mp hq.1
      obtain ⟨b,hb⟩ := (clockPoint_eq_period t (afterClock q 0)).mp hq.2
      exact ⟨q,Or.inr ⟨a,b,ha,hb⟩⟩
  · rintro ⟨q,⟨a,b,ha,hb⟩|⟨a,b,ha,hb⟩⟩
    · have hx : clockPoint r=afterSource q 0 := (clockPoint_eq_period _ _).mpr ⟨a,ha⟩
      have hy : clockPoint t=afterSource q 1 := (clockPoint_eq_period _ _).mpr ⟨b,hb⟩
      change clockPoint r≠clockPoint t ∧ afterCurve (clockPoint r)=afterCurve (clockPoint t)
      rw [hx,hy]
      exact ⟨afterSource_ne q,after_pair_eq q⟩
    · have hx : clockPoint r=afterSource q 1 := (clockPoint_eq_period _ _).mpr ⟨a,ha⟩
      have hy : clockPoint t=afterSource q 0 := (clockPoint_eq_period _ _).mpr ⟨b,hb⟩
      change clockPoint r≠clockPoint t ∧ afterCurve (clockPoint r)=afterCurve (clockPoint t)
      rw [hx,hy]
      exact ⟨(afterSource_ne q).symm,(after_pair_eq q).symm⟩
def occurrenceClock : Fin 8 → ℝ := ![3/8,399/640,5/8,51/8,4081/640,53/8,11119/640,139/8]
theorem occurrenceClock_strictMono : StrictMono occurrenceClock := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals norm_num at hij
  all_goals norm_num [occurrenceClock]
theorem ri_interval_only_B (r t : ℝ) (hr : r∈Icc (799/1280:ℝ) (8161/1280))
    (ht : t∈Icc (799/1280:ℝ) (8161/1280)) (hne : clockPoint r≠clockPoint t)
    (he : afterCurve (clockPoint r)=afterCurve (clockPoint t)) :
    (r=5/8 ∧ t=51/8) ∨ (r=51/8 ∧ t=5/8) := by
  have hro : r∈Ioo (0:ℝ) 28 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hto : t∈Ioo (0:ℝ) 28 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨q,hq|hq⟩ := (afterCurve_double_iff _ _ hne).mp he
  · have hx := clockPoint_injOn hro (afterClock_inside q 0) hq.1
    have hy := clockPoint_injOn hto (afterClock_inside q 1) hq.2
    fin_cases q
    · norm_num [afterClock] at hx hy
      linarith [hr.1]
    · exact Or.inl ⟨by simpa [afterClock] using hx,by simpa [afterClock] using hy⟩
    · norm_num [afterClock] at hx hy
      linarith [hr.1]
    · norm_num [afterClock] at hx hy
      linarith [hr.2]
  · have hx := clockPoint_injOn hro (afterClock_inside q 1) hq.1
    have hy := clockPoint_injOn hto (afterClock_inside q 0) hq.2
    fin_cases q
    · norm_num [afterClock] at hx hy
      linarith [hr.2]
    · exact Or.inr ⟨by simpa [afterClock] using hx,by simpa [afterClock] using hy⟩
    · norm_num [afterClock] at hx hy
      linarith [hr.2]
    · norm_num [afterClock] at hx hy
      linarith [hr.2]
def loopCurve (s : ℝ) : Plane := afterCurve (clockPoint (5/8+(23/4)*s))
theorem loopCurve_original (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    loopCurve s=beforeDiagram.curve (clockPoint (5/8+(23/4)*s)) := by
  apply afterCurve_off_middle
  intro hz
  have ht : 5/8+(23/4)*s∈Ioo (0:ℝ) 28 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hb := target_clock_bounds 2 _ ht hz
  change 277/16≤5/8+(23/4)*s ∧ 5/8+(23/4)*s≤283/16 at hb
  linarith [hs.2,hb.1]
theorem loopCurve_endpoints : loopCurve 0=loopCurve 1 := by
  change afterCurve (clockPoint (5/8+(23/4)*0))=afterCurve (clockPoint (5/8+(23/4)*1))
  norm_num
  exact after_pair_eq 1
theorem loopCurve_simple (s t : ℝ) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (he : loopCurve s=loopCurve t) : s=t ∨ (s=0 ∧ t=1) ∨ (s=1 ∧ t=0) := by
  let r := (5/8:ℝ)+(23/4)*s
  let u := (5/8:ℝ)+(23/4)*t
  have hr : r∈Icc (799/1280:ℝ) (8161/1280) := by dsimp [r]; constructor <;> linarith [hs.1,hs.2]
  have hu : u∈Icc (799/1280:ℝ) (8161/1280) := by dsimp [u]; constructor <;> linarith [ht.1,ht.2]
  by_cases hxy : clockPoint r=clockPoint u
  · have hr0 : r∈Ioo (0:ℝ) 28 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have hu0 : u∈Ioo (0:ℝ) 28 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hru := clockPoint_injOn hr0 hu0 hxy
    dsimp [r,u] at hru
    exact Or.inl (by linarith)
  · obtain ⟨h0,h1⟩|⟨h0,h1⟩ := ri_interval_only_B r u hr hu hxy he
    · dsimp [r,u] at h0 h1
      exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    · dsimp [r,u] at h0 h1
      exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
end KnotHolonomy.Family.M1TriangleReplacement
namespace KnotHolonomy.Family.M1TriangleReplacement
private theorem beforeClock_arc (i : Fin 8) (s : ℝ) (hs : s∈Icc 0 (TwoBoxClosedCurve.arcLength i)) :
    beforeDiagram.curve (clockPoint (TwoBoxClosedCurve.arcOffset i+s))=
      TwoBoxProjection.project (TwoBoxClosedCurve.prescribedArc (IntegerTwistTangle.decreasingWord 1)
        (IntegerTwistTangle.decreasingWord 1) i s) := by
  change TwoBoxProjection.project (TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord 1)
    (IntegerTwistTangle.decreasingWord 1) (Circle.exp (2*Real.pi/28*(TwoBoxClosedCurve.arcOffset i+s))))=_
  rw [TwoBoxClosedCurve.circleCurve_scaled_exp_arc _ _ i hs]
private theorem beforeClock_arc_x (i : Fin 8) (s : ℝ) (hs : s∈Icc 0 (TwoBoxClosedCurve.arcLength i)) :
    beforeDiagram.curve (clockPoint (TwoBoxClosedCurve.arcOffset i+s)) 0=
      TwoBoxClosedCurve.prescribedArc (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) i s 0 := by
  simpa only [TwoBoxProjection.project,Matrix.cons_val_zero] using congrFun (beforeClock_arc i s hs) 0
private theorem before_left_first_x (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    beforeDiagram.curve (clockPoint s) 0= -4+2*s := by
  have he := beforeClock_arc_x 0 s (by change s∈Icc (0:ℝ) 1; exact hs)
  norm_num [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,
    TwoBoxClosedCurve.directedBox,TwoBoxTangleClosure.leftBox,TwoBoxTangleClosure.leftPlacement,
    NormalizedIntegerTangle.normalizedMap] at he
  linarith
private theorem before_upper_x (s : ℝ) (hs : s∈Icc (0:ℝ) 2) :
    beforeDiagram.curve (clockPoint (1+s)) 0=TwoBoxTangleClosure.upperConnection s 0 := by
  have he := beforeClock_arc_x 1 s (by change s∈Icc (0:ℝ) 2; exact hs)
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,
    TwoBoxClosedCurve.actualConnection] using he
private theorem before_right_first_x (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    beforeDiagram.curve (clockPoint (3+s)) 0=
      3-Real.cos (NormalizedIntegerTangle.normalizedPhase (IntegerTwistTangle.decreasingWord 1) (1-s)) := by
  have he := beforeClock_arc_x 2 s (by change s∈Icc (0:ℝ) 1; exact hs)
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,
    TwoBoxClosedCurve.directedBox,TwoBoxTangleClosure.rightBox,TwoBoxTangleClosure.rightPlacement,
    NormalizedIntegerTangle.normalizedMap,SmoothTwistBox.strandSign] using he
private theorem before_lower_x (s : ℝ) (hs : s∈Icc (0:ℝ) 2) :
    beforeDiagram.curve (clockPoint (4+s)) 0=TwoBoxTangleClosure.lowerConnection s 0 := by
  have he := beforeClock_arc_x 3 s (by change s∈Icc (0:ℝ) 2; exact hs)
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,
    TwoBoxClosedCurve.actualConnection] using he
private theorem before_left_second_x (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    beforeDiagram.curve (clockPoint (6+s)) 0= -2-2*s := by
  have he := beforeClock_arc_x 4 s (by change s∈Icc (0:ℝ) 1; exact hs)
  norm_num [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,
    TwoBoxClosedCurve.directedBox,TwoBoxTangleClosure.leftBox,TwoBoxTangleClosure.leftPlacement,
    NormalizedIntegerTangle.normalizedMap] at he
  linarith
theorem loopCurve_right_bound (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : -(11/4:ℝ)≤loopCurve s 0 := by
  rw [loopCurve_original s hs]
  let r := (5/8:ℝ)+(23/4)*s
  change -(11/4:ℝ)≤beforeDiagram.curve (clockPoint r) 0
  have hrlo : 5/8≤r := by dsimp [r]; linarith [hs.1]
  have hrhi : r≤51/8 := by dsimp [r]; linarith [hs.2]
  by_cases h1 : r≤1
  · rw [before_left_first_x r ⟨by linarith,h1⟩]
    linarith
  by_cases h3 : r≤3
  · have hu : r-1∈Icc (0:ℝ) 2 := ⟨by linarith [lt_of_not_ge h1],by linarith⟩
    have he := before_upper_x (r-1) hu
    rw [show (1:ℝ)+(r-1)=r by ring] at he
    rw [he]
    linarith [(TwoBoxTangleClosure.upperConnection_bounds hu).1.1]
  by_cases h4 : r≤4
  · have hu : r-3∈Icc (0:ℝ) 1 := ⟨by linarith [lt_of_not_ge h3],by linarith⟩
    have he := before_right_first_x (r-3) hu
    rw [show (3:ℝ)+(r-3)=r by ring] at he
    rw [he]
    linarith [Real.cos_le_one (NormalizedIntegerTangle.normalizedPhase (IntegerTwistTangle.decreasingWord 1) (1-(r-3)))]
  by_cases h6 : r≤6
  · have hu : r-4∈Icc (0:ℝ) 2 := ⟨by linarith [lt_of_not_ge h4],by linarith⟩
    have he := before_lower_x (r-4) hu
    rw [show (4:ℝ)+(r-4)=r by ring] at he
    rw [he]
    linarith [(TwoBoxTangleClosure.lowerConnection_bounds hu).1.1]
  · have hu : r-6∈Icc (0:ℝ) 1 := ⟨by linarith [lt_of_not_ge h6],by linarith⟩
    have he := before_left_second_x (r-6) hu
    rw [show (6:ℝ)+(r-6)=r by ring] at he
    rw [he]
    linarith
end KnotHolonomy.Family.M1TriangleReplacement