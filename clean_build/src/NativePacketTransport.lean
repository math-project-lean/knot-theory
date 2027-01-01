import P026GG29TensorPackage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01

/-! Reindex the original native arrows and their literal transport maps at
fixed source and target fibres.  The maps are the original maps with equality
casts only; all laws below are read from the original transport laws. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
universe u v
variable {M : Type u} [TopologicalSpace M]
variable (A : NativeAtlasData M) (L : NativeAtlasLaws A)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

@[simp] theorem fibreCast_self {i : A.Chart} (h : i = i) (v : F i) : nativeFibreCast F h v = v := rfl
@[simp] theorem fibreCast_trans {i j k : A.Chart} (h : i = j) (h' : j = k) (v : F i) :
    nativeFibreCast F h' (nativeFibreCast F h v) = nativeFibreCast F (h.trans h') v := by
  cases h
  cases h'
  rfl

def fibreCastEquiv {i j : A.Chart} (h : i = j) : F i ≃L[ℝ] F j := by
  cases h
  exact ContinuousLinearEquiv.refl ℝ _
@[simp] theorem fibreCastEquiv_apply {i j : A.Chart} (h : i = j) (v : F i) :
    fibreCastEquiv A F h v = nativeFibreCast F h v := by cases h; rfl

structure Arrow (i j : A.Chart) where
  val : A.Arrow
  source : A.sourceChart val = i
  target : A.targetChart val = j

namespace Arrow
variable {A L F}
variable {i j k : A.Chart}

def ident (i : A.Chart) : Arrow A i i := ⟨L.identity i,L.identity_source i,L.identity_target i⟩
def inverse (a : Arrow A i j) : Arrow A j i :=
  ⟨L.inverse a.val,(L.inverse_source a.val).trans a.target,(L.inverse_target a.val).trans a.source⟩
def compose (a : Arrow A i j) (b : Arrow A j k) : Arrow A i k :=
  ⟨L.compose a.val b.val (a.target.trans b.source.symm),
   (L.compose_source _ _ _).trans a.source,(L.compose_target _ _ _).trans b.target⟩
def deck (i : A.Chart) (g : ZMod (A.order i)) : Arrow A i i :=
  ⟨L.deckArrow i g,L.deckArrow_source i g,L.deckArrow_target i g⟩

abbrev dom (a : Arrow A i j) := A.arrowDomain a.val
abbrev map (a : Arrow A i j) := A.arrow a.val

theorem source_mem (a : Arrow A i j) {x : A.Model} (hx : x ∈ a.dom) : x ∈ A.domain i := by
  rw [← a.source]
  exact A.arrowDomain_subset a.val hx

theorem target_mem (a : Arrow A i j) {x : A.Model} (hx : x ∈ a.dom) : a.map x ∈ A.domain j := by
  have h := A.arrow_mem a.val x hx
  rw [a.target] at h
  exact h

theorem projection (a : Arrow A i j) {x : A.Model} (hx : x ∈ a.dom) :
    A.projection j (a.map x) = A.projection i x := by
  have h := A.arrow_projection a.val x hx
  rw [a.source,a.target] at h
  exact h

variable (R : NativeLinearTransport A F) (RL : GG29Construction.TransportLaws A L F R)

def hom (a : Arrow A i j) (x : A.Model) : F i →L[ℝ] F j :=
  (fibreCastEquiv A F a.target).toContinuousLinearMap.comp
    ((R.overlap a.val x).comp (fibreCastEquiv A F a.source.symm).toContinuousLinearMap)

@[simp] theorem hom_apply (a : Arrow A i j) (x : A.Model) (v : F i) :
    a.hom R x v = nativeFibreCast F a.target
      (R.overlap a.val x (nativeFibreCast F a.source.symm v)) := by
  simp only [hom,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,fibreCastEquiv_apply]

include RL in
theorem hom_ident (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) (v : F i) :
    (ident (L := L) i).hom R x v = v := by
  have h := congrArg (nativeFibreCast F (L.identity_target i)) (RL.identity i x hx v)
  simpa only [hom_apply,ident,fibreCast_trans,fibreCast_self] using h

include RL in
theorem hom_compose (a : Arrow A i j) (b : Arrow A j k) (x : A.Model)
    (ha : x ∈ a.dom) (hb : a.map x ∈ b.dom) (v : F i) :
    (a.compose (L := L) b).hom R x v = b.hom R (a.map x) (a.hom R x v) := by
  have h := congrArg (nativeFibreCast F ((L.compose_target a.val b.val
    (a.target.trans b.source.symm)).trans b.target))
      (RL.compose a.val b.val (a.target.trans b.source.symm) x ha hb
        (nativeFibreCast F a.source.symm v))
  simpa only [hom_apply,compose,fibreCast_trans,fibreCast_self] using h

include RL in
theorem hom_inverse (a : Arrow A i j) (x : A.Model) (ha : x ∈ a.dom) (v : F i) :
    (a.inverse (L := L)).hom R (a.map x) (a.hom R x v) = v := by
  have h := congrArg (nativeFibreCast F ((L.inverse_target a.val).trans a.source))
    (RL.inverse a.val x ha (nativeFibreCast F a.source.symm v))
  simpa only [hom_apply,inverse,fibreCast_trans,fibreCast_self] using h

include RL in
theorem hom_deck (i : A.Chart) (g : ZMod (A.order i)) (x : A.Model)
    (hx : x ∈ A.domain i) (v : F i) :
    (deck (L := L) i g).hom R x v = R.deck i g x v := by
  have h := congrArg (nativeFibreCast F (L.deckArrow_target i g)) (RL.deckArrow i g x hx v)
  simpa only [hom_apply,deck,fibreCast_trans,fibreCast_self] using h

/-- Actual transport backwards along the same original inverse arrow. -/
def back (a : Arrow A i j) (x : A.Model) : F j →L[ℝ] F i :=
  (a.inverse (L := L)).hom R (a.map x)

include RL in
theorem back_hom (a : Arrow A i j) (x : A.Model) (ha : x ∈ a.dom) (v : F i) :
    a.back (L := L) R x (a.hom R x v) = v := hom_inverse R RL a x ha v

include RL in
theorem hom_back (a : Arrow A i j) (x : A.Model) (ha : x ∈ a.dom) (v : F j) :
    a.hom R x (a.back (L := L) R x v) = v := by
  have h := hom_inverse R RL (a.inverse (L := L)) (a.map x) (L.inverse_mem a.val x ha) v
  simpa only [back,hom_apply,inverse,map,L.inverse_involutive,L.inverse_apply a.val x ha] using h

include RL in
theorem hom_injective (a : Arrow A i j) (x : A.Model) (ha : x ∈ a.dom) :
    Injective (a.hom R x) := by
  intro v w h
  have hh := congrArg (a.back (L := L) R x) h
  simpa only [back_hom R RL a x ha] using hh

end Arrow
#print axioms Arrow.hom_compose
#print axioms Arrow.hom_back
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
