import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalSignedBoxIntegralUnit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalChartPushesOriginalPair
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 GC02 PD05
private theorem samePairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ) {A : Set X} {B : Set Y}
    (g f : C(X,Y)) (eg : g=f) (mg : MapsTo g A B) (mf : MapsTo f A B) (z : integralRelativeHomology k A) :
    integralRelativeHomologyMap k g mg z = integralRelativeHomologyMap k f mf z := by subst f;rfl
private theorem rawSeamAvoid {X : Type} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X DoubleCoordinates) (g : C(V 4,X))
    (u : Raw3) (r ε : ℝ) (hr : 0<r) (he : 0<ε)
    (clock : ∀ y,tangentNormalSplit4.symm (e (g y)) = trueSeamClock u r ε y)
    (p : V 4) (hp : ∀ i,|p i|<1) : MapsTo g wall {(g p)}ᶜ := by
  let b := centeredTimeFirstBox r ε hr he p
  have seen : MapsTo b wall {(0:V 4)}ᶜ := (linearPreservesPuncture (innerBoxEquiv r ε hr he)).comp (centeredClamp_avoids p hp)
  intro y hy eq;apply seen hy
  change g y = g p at eq;change b y = 0
  rw [show b y = trueSeamClock u r ε y - trueSeamClock u r ε p from centeredTimeFirstBox_eq_clock u r ε hr he p y hp,←clock y,eq,clock p,sub_self]
private theorem rawSeamCorrectedClock {X : Type} [TopologicalSpace X] [T1Space X]
    (e : OpenPartialHomeomorph X DoubleCoordinates) (g : C(V 4,X)) (sub : ∀ y,g y ∈ e.source)
    (s : ℝ) (hh : s^2=1) (u : Raw3) (r ε : ℝ) (hr : 0<r) (he : 0<ε)
    (clock : ∀ y,tangentNormalSplit4.symm (e (g y)) = trueSeamClock u r ε y)
    (p : V 4) (hp : ∀ i,|p i|<1) :
    let Q := convertChartModel tangentNormalSplit4.symm (signedNativePointChart e s hh)
    let subQ : ∀ y,g y ∈ Q.source := fun y => ⟨⟨sub y,trivial⟩,trivial⟩
    physicalChartReadMap Q g subQ (g p) = ((correctedClockAxes s hh : V 4 ≃L[ℝ] V 4) : C(V 4,V 4)).comp (centeredTimeFirstBox r ε hr he p) := by
  let Q := convertChartModel tangentNormalSplit4.symm (signedNativePointChart e s hh)
  have subQ (y : V 4) : g y ∈ Q.source := ⟨⟨sub y,trivial⟩,trivial⟩
  let b := centeredTimeFirstBox r ε hr he p
  let J := correctedClockAxes s hh
  have eq (y : V 4) : Q (g y) = J (trueSeamClock u r ε y) := by
    rw [←clock y]
    change tangentNormalSplit4.symm ((actualPointOrientationCorrectionIso s hh) (e (g y))) =
      tangentNormalSplit4.symm ((actualPointOrientationCorrectionIso s hh) (tangentNormalSplit4 (tangentNormalSplit4.symm (e (g y)))))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  apply ContinuousMap.ext;intro y
  rw [physicalChartReadMap_pt,eq,eq,←map_sub]
  exact congrArg J (centeredTimeFirstBox_eq_clock u r ε hr he p y hp).symm
theorem physicalSeamBox_recovers_original_unit {X : Type} [TopologicalSpace X] [T1Space X]
    (e : OpenPartialHomeomorph X DoubleCoordinates) (g : C(V 4,X)) (sub : ∀ y,g y ∈ e.source)
    (s : ℝ) (hh : s^2=1) (u : Raw3) (r ε : ℝ) (hr : 0<r) (he : 0<ε)
    (clock : ∀ y,tangentNormalSplit4.symm (e (g y)) = trueSeamClock u r ε y)
    (p : V 4) (hp : ∀ i,|p i|<1) :
    let Q := convertChartModel tangentNormalSplit4.symm (signedNativePointChart e s hh)
    ∃ (hg : MapsTo g wall {(g p)}ᶜ) (hQ : g p ∈ Q.source),
      physicalChartToZero 4 Q (g p) hQ (integralRelativeHomologyMap 4 g hg (signInteger (-s) • wallCubeClass)) = literalFourClass := by
  let Q := convertChartModel tangentNormalSplit4.symm (signedNativePointChart e s hh)
  have subQ (y : V 4) : g y ∈ Q.source := ⟨⟨sub y,trivial⟩,trivial⟩
  let b := centeredTimeFirstBox r ε hr he p
  let J := correctedClockAxes s hh
  have seen : MapsTo b wall {(0:V 4)}ᶜ := (linearPreservesPuncture (innerBoxEquiv r ε hr he)).comp (centeredClamp_avoids p hp)
  have hg := rawSeamAvoid e g u r ε hr he clock p hp
  have fit := rawSeamCorrectedClock e g sub s hh u r ε hr he clock p hp
  refine ⟨hg,subQ p,?_⟩
  have val := physicalRead_push_class 4 Q g subQ (g p) (subQ p) hg (signInteger (-s) • wallCubeClass)
  exact val.trans ((samePairMap 4 _ _ fit _ ((linearPreservesPuncture J).comp seen) _).trans (genuine_signed_box_integral_unit s hh r ε hr he p hp))
#print axioms physicalSeamBox_recovers_original_unit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
