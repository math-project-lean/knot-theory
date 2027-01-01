import P037CalibratedActionCharts
import P037ActualProductDeckCoordinates
import P037OutgoingGlobalCalibration

/-! Propagation of the original cap-local deck orientation through the
actual signed collar and its own full cylinder. The input in this helper
is discharged by the separately proved original GC01 cap action theorem;
it is not an input to the final GG43 factory. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOrientation
open P037OriginalFlat P037NativeAtlas P037ActualNative P037ActualProductDeck
open P037Calibration P037ProductCalibration P037OutgoingCalibration P037ProductAction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG25Canonical
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Y" => OutgoingBoundary x d n
local notation "Tail" => Y × gg40SignedTailTime B.gamma
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "R" => actualGG40SignedTailPosting x d n hn S anchor B
local notation "C" => outgoingMatchedCharts x d S hS anchor hn B
local notation "ε" => coordinateSign x d n hn
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  SourceCapFilledChartedSpace.capFilledChartedSpace x d n (NeZero.pos n)

def capChange (k : ZMod n) (i j : U ⊕ (OutgoingChartIndex x d n hn × ℝ)) :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  globalDeckChange (𝓡 4) C F k i j

def CapPositive : Prop :=
  ∀ (k : ZMod n) (p q : U) (z : E4),
    z ∈ (capChange x d n hn S anchor B hS k (.inl p) (.inl q)).source →
    0 < capSign x d n q (capChange x d n hn S anchor B hS k (.inl p) (.inl q) z) *
      (fderiv ℝ (capChange x d n hn S anchor B hS k (.inl p) (.inl q)) z).det * capSign x d n p z

variable (capPositive : CapPositive x d n hn S anchor B hS)

private theorem cap_posting_iteration (k : ZMod n) (a : U) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    F k (L a)=L ((outgoingActualPositiveDeckInterior x d n)^[k.val] a) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hc : Semiconj L (outgoingActualPositiveDeckInterior x d n)
      (outgoingActualPositiveDeckHomeomorph x d n hn) :=
    fun p => (outgoingActualPositiveDeck_on_left x d n hn p).symm
  change nativeIterateHomeomorph (outgoingActualPositiveDeckHomeomorph x d n hn) k.val (L a)=_
  rw [nativeIterateHomeomorph_apply]
  exact (hc.iterate_right k.val a).symm

include capPositive in
theorem positive_at_cap (k : ZMod n) (i j : U ⊕ (OutgoingChartIndex x d n hn × ℝ))
    (z : E4) (hz : z ∈ (capChange x d n hn S anchor B hS k i j).source)
    (a : U)
    (ha : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B; (C i).symm z=L a) :
    0 < ε j (capChange x d n hn S anchor B hS k i j z) *
      (fderiv ℝ (capChange x d n hn S anchor B hS k i j) z).det * ε i z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let b := (outgoingActualPositiveDeckInterior x d n)^[k.val] a
  obtain ⟨p,hp⟩ := P037OutgoingAtlas.capChart_cover x d n hn a
  obtain ⟨q,hq⟩ := P037OutgoingAtlas.capChart_cover x d n hn b
  have hps : (C i).symm z ∈ (C (.inl p)).source := by
    rw [ha]
    exact ⟨a,hp,rfl⟩
  have hqs : F k ((C i).symm z) ∈ (C (.inl q)).source := by
    rw [ha,cap_posting_iteration x d n hn S anchor B hS]
    exact ⟨b,hq,rfl⟩
  let v := C (.inl p) ((C i).symm z)
  have hlocal : v ∈ (capChange x d n hn S anchor B hS k (.inl p) (.inl q)).source := by
    refine ⟨⟨(C (.inl p)).map_source hps,mem_univ _⟩,?_⟩
    exact (congrArg (fun r : N => F k r ∈ (C (.inl q)).source)
      ((C (.inl p)).left_inv hps)).mpr hqs
  have hvalue : capChange x d n hn S anchor B hS k (.inl p) (.inl q) v =
      C (.inl q) (F k ((C i).symm z)) :=
    congrArg (fun r : N => C (.inl q) (F k r)) ((C (.inl p)).left_inv hps)
  have hpos := capPositive k p q v hlocal
  rw [hvalue] at hpos
  exact action_positive_of_one_pair (𝓡 4) C ε
    (fun i z _ => coordinateSign_square x d n hn i z)
    (coordinateSign_positive x d n hn S anchor B hS) (F k)
    i j (.inl p) (.inl q) z hz hps hqs hpos

include hS in
private theorem negative_in_cap (q : Tail) (hq : q.2.val<0) : ∃ a : U, R q=L a := by
  let t : Geometry.GG40OutgoingAuxiliary.gg40NegativeTime B.gamma := ⟨q.2.val,⟨q.2.property,hq⟩⟩
  let v := (q.1,t)
  let a := P037OutgoingAtlas.negativeCap x d n hn S anchor B hS v
  refine ⟨a,?_⟩
  apply Eq.symm
  apply (P037OutgoingAtlas.overlap_bridge x d n hn S anchor B hS a q).mpr
  apply (P037OpenPartial.fullSource_bridge
    (P037OutgoingAtlas.negativeCap x d n hn S anchor B hS).toOpenPartialHomeomorph
    (P037OutgoingAtlas.negativeTail x d n hn S anchor B).toOpenPartialHomeomorph
    (P037OutgoingAtlas.negativeCap_source x d n hn S anchor B hS)
    (P037OutgoingAtlas.negativeTail_source x d n hn S anchor B) a q).mpr
  refine ⟨v,rfl,?_⟩
  exact (P037OutgoingAtlas.negativeTail_value x d n hn S anchor B v).trans (by
    apply Prod.ext <;> rfl)

include capPositive in
theorem negative_tail_positive (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ)
    (q : Tail) (hneg : q.2.val<0)
    (hi : q.1 ∈ (outgoingFixedBoundaryChart x d n hn ia.1).source)
    (hj : outgoingBoundaryAction n x d hn k q.1 ∈ (outgoingFixedBoundaryChart x d n hn ja.1).source) :
    let z := P037OutgoingAtlas.tailChart x d n hn S anchor B ia q
    let H := outgoingTailChange n x d hn S anchor B hS k ia ja
    0 < tailSign x d n hn ja (H z) * (fderiv ℝ H z).det * tailSign x d n hn ia z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let z := P037OutgoingAtlas.tailChart x d n hn S anchor B ia q
  have hz := outgoingTail_at_source n x d hn S anchor B hS k ia ja q hi hj
  obtain ⟨a,ha⟩ := negative_in_cap x d n hn S anchor B hS q hneg
  have hq : q ∈ (P037OutgoingAtlas.tailChart x d n hn S anchor B ia).source :=
    outgoingTail_chart_source n x d hn S anchor B ia q hi
  have hinv : (C (.inr ia)).symm z=L a := by
    change R ((P037OutgoingAtlas.tailChart x d n hn S anchor B ia).symm z)=L a
    exact (congrArg R ((P037OutgoingAtlas.tailChart x d n hn S anchor B ia).left_inv hq)).trans ha
  exact positive_at_cap x d n hn S anchor B hS capPositive k (.inr ia) (.inr ja) z hz a hinv

include capPositive in
theorem cylinder_global_chart (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja).source) :
    let G := globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja
    0 < outgoingCylinderSign x d n hn ja (G z) * (fderiv ℝ G z).det * outgoingCylinderSign x d n hn ia z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let G := globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja
  let p := (outgoingCylinderChartE4 x d n hn ia).symm z
  have hp := (outgoingCylinderChartE4 x d n hn ia).map_target hz.1.1
  have hip : p.1 ∈ (outgoingFixedBoundaryChart x d n hn ia.1).source := by
    rw [outgoingCylinderChartE4_source] at hp;exact hp.1
  have hjp : outgoingBoundaryAction n x d hn k p.1 ∈ (outgoingFixedBoundaryChart x d n hn ja.1).source := by
    have h := hz.2
    change outgoingCylinderFiniteDiffeomorph x d n hn k p ∈ (outgoingCylinderChartE4 x d n hn ja).source at h
    rw [outgoingCylinder_action,outgoingCylinderChartE4_source] at h;exact h.1
  let c := p.2+B.gamma/2
  let ia' : OutgoingChartIndex x d n hn × ℝ := (ia.1,ia.2+c)
  let ja' : OutgoingChartIndex x d n hn × ℝ := (ja.1,ja.2+c)
  let q : Tail := (p.1,⟨-B.gamma/2,by
    change -B.gamma < -B.gamma/2
    have hp : 0 < B.gamma := B.gamma_pos
    simpa only [neg_div] using (neg_lt_neg (half_lt_self hp))⟩)
  have hv : P037OutgoingAtlas.tailChart x d n hn S anchor B ia' q=z := by
    calc
      _ = outgoingCylinderChartE4 x d n hn ia p := by
        change originalProductCoordinates.symm (outgoingFixedBoundaryChart x d n hn ia.1 p.1,-B.gamma/2+(ia.2+c)) =
          originalProductCoordinates.symm (outgoingFixedBoundaryChart x d n hn ia.1 p.1,p.2+ia.2)
        congr 1
        apply Prod.ext
        · rfl
        · dsimp [c];ring
      _ = z := (outgoingCylinderChartE4 x d n hn ia).right_inv hz.1.1
  let H := outgoingTailChange n x d hn S anchor B hS k ia' ja'
  have hH : z ∈ H.source := by
    rw [←hv]
    exact outgoingTail_at_source n x d hn S anchor B hS k ia' ja' q hip hjp
  have he : outgoingExpression n x d hn k ia' ja'=outgoingExpression n x d hn k ia ja :=
    expression_shift originalProductCoordinates.symm
      (outgoingFixedBoundaryChart x d n hn ia.1) (outgoingFixedBoundaryChart x d n hn ja.1)
      ia.2 ja.2 c (outgoingBoundaryAction n x d hn k)
  have hval : H z=G z :=
    (outgoingTail_value n x d hn S anchor B hS k ia' ja' z hH).trans
      ((congrFun he z).trans (outgoingCylinder_value n x d hn k ia ja z hz).symm)
  have hder : fderiv ℝ H z=fderiv ℝ G z :=
    (outgoingTail_derivative n x d hn S anchor B hS k ia' ja' z hH).trans
      ((congrArg (fun f : E4 → E4 => fderiv ℝ f z) he).trans
        (outgoingCylinder_derivative n x d hn k ia ja z hz).symm)
  have hneg : q.2.val<0 := by
    change -B.gamma/2<0
    have hp : 0 < B.gamma := B.gamma_pos
    simpa only [neg_div] using (neg_lt_zero.mpr (half_pos hp))
  have hpos := negative_tail_positive x d n hn S anchor B hS capPositive k ia' ja' q hneg hip hjp
  dsimp only at hpos
  rw [hv,hval,hder] at hpos
  change 0 < (-outgoingCylinderSign x d n hn ja (G z)) * (fderiv ℝ G z).det *
    (-outgoingCylinderSign x d n hn ia z) at hpos
  simpa only [neg_mul,mul_neg,neg_neg] using hpos

include capPositive in
theorem tail_pair_positive (k : ZMod n) (ia ja : OutgoingChartIndex x d n hn × ℝ)
    (z : E4) (hz : z ∈ (outgoingTailChange n x d hn S anchor B hS k ia ja).source) :
    let H := outgoingTailChange n x d hn S anchor B hS k ia ja
    0 < tailSign x d n hn ja (H z) * (fderiv ℝ H z).det * tailSign x d n hn ia z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let H := outgoingTailChange n x d hn S anchor B hS k ia ja
  let q := (P037OutgoingAtlas.tailChart x d n hn S anchor B ia).symm z
  have hq : q ∈ (P037OutgoingAtlas.tailChart x d n hn S anchor B ia).source :=
    (P037OutgoingAtlas.tailChart x d n hn S anchor B ia).map_target hz.1.1
  have hi := P037OutgoingCalibration.tailChart_original_source x d n hn S anchor B ia q hq
  have hj : outgoingBoundaryAction n x d hn k q.1 ∈ (outgoingFixedBoundaryChart x d n hn ja.1).source := by
    have h := hz.2
    change F k (R q) ∈ R '' (P037OutgoingAtlas.tailChart x d n hn S anchor B ja).source at h
    have h' := (congrArg (fun p : N => p ∈ R '' (P037OutgoingAtlas.tailChart x d n hn S anchor B ja).source)
      (outgoingTail_action n x d hn S anchor B hS k q)).mp h
    obtain ⟨r,hr,he⟩ := h' 
    have hf : (outgoingBoundaryAction n x d hn k q.1,q.2) ∈
        (P037OutgoingAtlas.tailChart x d n hn S anchor B ja).source :=
      (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B).injective he ▸ hr
    exact P037OutgoingCalibration.tailChart_original_source x d n hn S anchor B ja _ hf
  let p : OutgoingCylinder x d n := (q.1,q.2.val)
  have hip : p ∈ (outgoingCylinderChartE4 x d n hn ia).source := by
    rw [outgoingCylinderChartE4_source]
    exact ⟨hi,mem_univ _⟩
  have hjp : outgoingCylinderFiniteDiffeomorph x d n hn k p ∈
      (outgoingCylinderChartE4 x d n hn ja).source := by
    rw [outgoingCylinder_action,outgoingCylinderChartE4_source]
    exact ⟨hj,mem_univ _⟩
  have hpv : outgoingCylinderChartE4 x d n hn ia p=z :=
    (P037OutgoingAtlas.tailChart x d n hn S anchor B ia).right_inv hz.1.1
  have hpi : (outgoingCylinderChartE4 x d n hn ia).symm z=p :=
    (congrArg (outgoingCylinderChartE4 x d n hn ia).symm hpv.symm).trans
      ((outgoingCylinderChartE4 x d n hn ia).left_inv hip)
  let G := globalDeckChange OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn) k ia ja
  have hG : z ∈ G.source := by
    refine ⟨⟨hpv ▸ (outgoingCylinderChartE4 x d n hn ia).map_source hip,mem_univ _⟩,?_⟩
    exact (congrArg (fun r => outgoingCylinderFiniteDiffeomorph x d n hn k r ∈
      (outgoingCylinderChartE4 x d n hn ja).source) hpi).mpr hjp
  have hval : H z=G z :=
    (outgoingTail_value n x d hn S anchor B hS k ia ja z hz).trans
      (outgoingCylinder_value n x d hn k ia ja z hG).symm
  have hder : fderiv ℝ H z=fderiv ℝ G z :=
    (outgoingTail_derivative n x d hn S anchor B hS k ia ja z hz).trans
      (outgoingCylinder_derivative n x d hn k ia ja z hG).symm
  have hpos := cylinder_global_chart x d n hn S anchor B hS capPositive k ia ja z hG
  change 0 < outgoingCylinderSign x d n hn ja (G z) * (fderiv ℝ G z).det *
    outgoingCylinderSign x d n hn ia z at hpos
  rw [←hval,←hder] at hpos
  change 0 < (-outgoingCylinderSign x d n hn ja (H z)) * (fderiv ℝ H z).det *
    (-outgoingCylinderSign x d n hn ia z)
  simpa only [neg_mul,mul_neg,neg_neg] using hpos

include capPositive in
theorem global_chart (k : ZMod n) (i j : U ⊕ (OutgoingChartIndex x d n hn × ℝ))
    (z : E4) (hz : z ∈ (capChange x d n hn S anchor B hS k i j).source) :
    0 < ε j (capChange x d n hn S anchor B hS k i j z) *
      (fderiv ℝ (capChange x d n hn S anchor B hS k i j) z).det * ε i z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let p := (C i).symm z
  have hp : p ∈ range L ∪ range R := by
    rw [actualGG40SignedTailPosting_cover]
    exact mem_univ p
  rcases hp with ⟨a,ha⟩ | ⟨q,hq⟩
  · exact positive_at_cap x d n hn S anchor B hS capPositive k i j z hz a ha.symm
  · obtain ⟨ii,hii⟩ := outgoingFixedBoundaryChart_cover x d n hn q.1
    obtain ⟨jj,hjj⟩ := outgoingFixedBoundaryChart_cover x d n hn (outgoingBoundaryAction n x d hn k q.1)
    let ia : OutgoingChartIndex x d n hn × ℝ := (ii,0)
    let ja : OutgoingChartIndex x d n hn × ℝ := (jj,0)
    have hiq : q ∈ (P037OutgoingAtlas.tailChart x d n hn S anchor B ia).source :=
      outgoingTail_chart_source n x d hn S anchor B ia q hii
    have hjq : (outgoingBoundaryAction n x d hn k q.1,q.2) ∈
        (P037OutgoingAtlas.tailChart x d n hn S anchor B ja).source :=
      outgoingTail_chart_source n x d hn S anchor B ja (outgoingBoundaryAction n x d hn k q.1,q.2) hjj
    have hia : p ∈ (C (.inr ia)).source := hq ▸ ⟨q,hiq,rfl⟩
    have hja : F k p ∈ (C (.inr ja)).source := by
      have he : F k p = R (outgoingBoundaryAction n x d hn k q.1,q.2) :=
        (congrArg (F k) hq.symm).trans (outgoingTail_action n x d hn S anchor B hS k q)
      exact he.symm ▸ ⟨(outgoingBoundaryAction n x d hn k q.1,q.2),hjq,rfl⟩
    let v := C (.inr ia) p
    have hv : v ∈ (outgoingTailChange n x d hn S anchor B hS k ia ja).source := by
      refine ⟨⟨(C (.inr ia)).map_source hia,mem_univ _⟩,?_⟩
      exact (congrArg (fun r : N => F k r ∈ (C (.inr ja)).source)
        ((C (.inr ia)).left_inv hia)).mpr hja
    have hvalue : outgoingTailChange n x d hn S anchor B hS k ia ja v = C (.inr ja) (F k p) :=
      congrArg (fun r : N => C (.inr ja) (F k r)) ((C (.inr ia)).left_inv hia)
    have hpos := tail_pair_positive x d n hn S anchor B hS capPositive k ia ja v hv
    dsimp only at hpos
    rw [hvalue] at hpos
    exact action_positive_of_one_pair (𝓡 4) C ε
      (fun i z _ => coordinateSign_square x d n hn i z)
      (coordinateSign_positive x d n hn S anchor B hS) (F k)
      i j (.inr ia) (.inr ja) z hz hia hja hpos


#print axioms positive_at_cap
#print axioms negative_tail_positive
#print axioms cylinder_global_chart
#print axioms global_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingOrientation
