import P040DG11ActualTransverseChart
import P040DG11ActualBoxHomotopy
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
open Set Function Metric CategoryTheory
open scoped Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG07 P040DG03 P040DG06
variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y E4)
variable (ec : ∀ p, p ∈ (e p).source) {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)
variable {S : Type} [TopologicalSpace S] (a b : C(S,Y))

lemma pairCoincidences_avoids : MapsTo (orderedPairMap a b)
    (pairCoincidences Y a b)ᶜ (actualDiagonal (X:=Y))ᶜ := by
  intro q hq h
  exact hq h

namespace ActualTransverseChart
variable {Y e a b} {p : pairCoincidences Y a b}
variable (C : ActualTransverseChart Y e a b p)

def actualRegularCoordinates : RegularZeroCoordinates (pairCoincidences Y a b) p.val :=
  C.regularCoordinates (G.radius (a p.val)) (G.radius_pos (a p.val))
    (C.stableWindow ec (G.radius (a p.val)))

/-- The entire local diagram is built from the actual ordered maps, the
retained normal box, and a ball obtained by derivative shrinking. -/
def zeroBallDiagram (r : ℝ) (hr : 0<r)
    (inside : ball (0:E4) r ⊆ (C.actualRegularCoordinates ec G).chart.target ∩
      (C.actualRegularCoordinates ec G).window)
    (avoid : ∀ v ∈ ball (0:E4) r, v ≠ 0 → ∀ t : I,
      (C.actualRegularCoordinates ec G).derivative v + (t:ℝ) •
        ((C.actualRegularCoordinates ec G).normal v -
          (C.actualRegularCoordinates ec G).derivative v) ≠ 0) :
    ZeroBallDiagram (pairCoincidences Y a b) (actualDiagonal (X:=Y))
      (orderedPairMap a b) (pairCoincidences_avoids Y a b) p := by
  let R := G.radius (a p.val)
  let W := C.stableWindow ec R
  let c := C.actualRegularCoordinates ec G
  let param := c.ballMap r (fun v hv => (inside hv).1)
  let N : C(ball (0:E4) r,E4) :=
    ⟨fun v => C.scaledNormal R v, ((C.scaledNormal_continuousOn R).mono
      (fun v hv => W.inside (inside hv).2)).domRestrict⟩
  let B : C(ball (0:E4) r,E4) :=
    ⟨fun v => C.scaledBase R v, ((C.scaledBase_continuousOn R).mono
      (fun v hv => W.inside (inside hv).2)).domRestrict⟩
  have hits := c.ballMap_hits p.property r hr inside avoid
  have np : MapsTo N ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ) := by
    intro v hv
    have nz : (v:E4) ≠ 0 := fun h => hv (Subtype.ext h)
    have h := avoid v v.property nz 1
    change c.normal (v:E4) ≠ 0
    simpa using h
  have asrc : ∀ w, a (param w) ∈ (e (a p.val)).source :=
    fun w => (W.inside (inside w.property).2).1.2
  have bsrc : ∀ w, b (param w) ∈ (e (a p.val)).source :=
    fun w => (W.inside (inside w.property).2).2.2
  have hn : ∀ w, G.radius (a p.val) • N w =
      e (a p.val) (b (param w)) - e (a p.val) (a (param w)) := by
    intro w
    change R • (R⁻¹ • C.rawNormal w) = C.rawNormal w
    rw [smul_smul,mul_inv_cancel₀ (G.radius_pos _).ne',one_smul]
  have hb : ∀ w, G.radius (a p.val) • B w =
      e (a p.val) (a (param w)) - e (a p.val) (a p.val) := by
    intro w
    change R • (R⁻¹ • (e (a p.val) (a (C.chart.symm w)) - e (a p.val) (a p.val))) = _
    rw [smul_smul,mul_inv_cancel₀ (G.radius_pos _).ne',one_smul]
    rfl
  refine
    { radius := r
      radius_positive := hr
      param := param
      center := c.ballMap_center r hr _
      hits := hits
      normal := N
      normal_puncture := np
      normal_germ := C.scaledNormal R
      normal_readback := fun _ => rfl
      normal_zero := C.scaledNormal_zero R
      derivative := c.derivative
      has_derivative := c.has_derivative
      straight_avoids := ?_
      fibre := actualBoxNormalFiber Y e ec G (a p.val)
      homotopy := ?_ }
  · intro w hw s
    exact avoid w w.property (fun he => hw (Subtype.ext he)) s
  · have H := actualBoxPairHomotopy Y e ec G
      ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) (a p.val)
      (a.comp param) (b.comp param) asrc bsrc N B hn hb
      (fun w => W.clamp_normal w (inside w.property).2)
      (fun w => W.clamp_base w (inside w.property).2) np
    convert H using 1 <;> apply TopPair.hom_ext_of_fst <;> rfl

theorem zeroBallDiagram_sign (r : ℝ) (hr : 0<r) inside avoid :
    (C.zeroBallDiagram ec G r hr inside avoid).sign =
      (SignType.sign (LinearMap.det C.derivative.toLinearMap) : ℤ) := by
  change (SignType.sign (LinearMap.det
    (positiveRadiusDerivative (G.radius (a p.val)) (G.radius_pos _) C.derivative).toLinearMap) : ℤ) = _
  rw [positiveRadiusDerivative_sign]

end ActualTransverseChart
#print axioms ActualTransverseChart.zeroBallDiagram
#print axioms ActualTransverseChart.zeroBallDiagram_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
