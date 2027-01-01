import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05CenteredChartKeepsLocalClass
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]

def castLocal {a b : Y} (n : ℕ) (h : a = b) :
    integralLocalHomology n a →ₗ[ℤ] integralLocalHomology n b :=
  (eqToHom (congrArg (integralLocalHomology n) h)).hom

theorem castLocal_comp {a b c : Y} (n : ℕ) (h : a = b) (k : b = c) :
    (castLocal n k).comp (castLocal n h) = castLocal n (h.trans k) := by
  subst b
  subst c
  rfl

private theorem germPairMaps_congr {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (n : ℕ) {f g : C(U,V)} (h : f = g) {A : Set U} {B : Set V}
    (hf : MapsTo f A B) (hg : MapsTo g A B) :
    integralRelativeHomologyMap n f hf = integralRelativeHomologyMap n g hg := by
  subst g
  rfl

/-- Equality on a genuine open overlap identifies the actual local homology
map. Both maps are read through the same excision isomorphism, not truncated
or extended by unrelated homology classes. -/
theorem actualChart_localMap_germ_congr (n : ℕ) (e f : OpenPartialHomeomorph X Y)
    (p : X) (he : p ∈ e.source) (hf : p ∈ f.source)
    (U : Set X) (hU : IsOpen U) (hp : p ∈ U) (ue : U ⊆ e.source) (uf : U ⊆ f.source)
    (eq : EqOn e f U) :
    (castLocal n (eq hp)).comp (integralLocalHomologyOpenPartialHomeomorphIso n e p he).hom.hom =
      (integralLocalHomologyOpenPartialHomeomorphIso n f p hf).hom.hom := by
  let J := integralLocalHomologyNeighborhoodIso n p U hU hp
  let F : C(U,Y) := ⟨fun x => f x,(f.continuousOn.mono uf).domRestrict⟩
  let E : C(U,Y) := ⟨fun x => e x,(e.continuousOn.mono ue).domRestrict⟩
  have maps : E = F := ContinuousMap.ext (fun x => eq x.property)
  let B := ({(⟨p,hp⟩ : U)} : Set U)ᶜ
  have ea : MapsTo E B ({e p}ᶜ) :=
    fun x hx h => hx (Subtype.ext (e.injOn (ue x.property) he h))
  have fa : MapsTo F B ({f p}ᶜ) :=
    fun x hx h => hx (Subtype.ext (f.injOn (uf x.property) hf h))
  have fE : MapsTo E B ({f p}ᶜ) := maps.symm ▸ fa
  have first : (integralLocalHomologyOpenPartialHomeomorphIso n e p he).hom.hom.comp J.hom.hom =
      integralRelativeHomologyMap n E ea :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e p U hU hp ue
  have second : (integralLocalHomologyOpenPartialHomeomorphIso n f p hf).hom.hom.comp J.hom.hom =
      integralRelativeHomologyMap n F fa :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n f p U hU hp uf
  have equal := germPairMaps_congr n maps fE fa
  apply LinearMap.ext
  intro a
  obtain ⟨b,hb⟩ := J.toLinearEquiv.surjective a
  change J.hom.hom b = a at hb
  rw [←hb]
  exact (congrArg (castLocal n (eq hp)) (LinearMap.congr_fun first b)).trans
    ((local_targetPoint_cast n B E (eq hp) ea fE b).trans
      ((LinearMap.congr_fun equal b).trans (LinearMap.congr_fun second b).symm))

#print axioms actualChart_localMap_germ_congr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
