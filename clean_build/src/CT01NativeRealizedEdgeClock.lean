import CT01OriginalRetainedSignedSuppliers
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
namespace CT01NativeRealizedEdgeClock

private def toUnit (t : InteriorParameter) : unitInterval := ⟨t.val,t.property.1.le,t.property.2.le⟩
private theorem continuous_toUnit : Continuous toUnit := continuous_subtype_val.subtype_mk _
variable {S : Type} [TopologicalSpace S]

/-- Genuine native edge clock, arbitrarily extended by 0 off this open graph
edge. No inverse angular chart or positivity of a time normalization is used. -/
def actualClock (f : C(S,Graph)) (e : Fin 2) (z : S) : unitInterval := by
  classical
  exact if h : f z ∈ edgeOpen source target e then
    toUnit (edgeCoordinate source target e ⟨f z,h⟩) else 0

theorem actualClock_continuousOn (f : C(S,Graph)) (e : Fin 2) (W : Set S)
    (hw : ∀ z∈W, f z∈edgeOpen source target e) : ContinuousOn (actualClock f e) W := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let g : W → edgeOpen source target e := fun x => ⟨f x.val,hw _ x.property⟩
  have cg : Continuous g := (f.continuous.comp continuous_subtype_val).subtype_mk _
  have c := continuous_toUnit.comp ((continuous_edgeCoordinate source target e).comp cg)
  apply c.congr
  intro z
  change toUnit (edgeCoordinate source target e (g z)) = actualClock f e z.val
  simp only [actualClock,dite_eq_left (hw _ z.property),g]

theorem actualClock_edge (f : C(S,Graph)) (e : Fin 2) (z : S) (v : unitInterval)
    (hv : 0<(v:ℝ) ∧ (v:ℝ)<1) (hz : f z=edgeMap source target e v) :
    actualClock f e z = v := by
  let s : InteriorParameter := ⟨v.val,hv⟩
  have he : f z = interiorMap source target e s := hz
  have hm : interiorMap source target e s ∈ edgeOpen source target e :=
    (interior_mem_edgeOpen source target e e s).mpr rfl
  have h : f z∈edgeOpen source target e := he ▸ hm
  simp only [actualClock,dite_eq_left h]
  have pt : (⟨f z,h⟩ : edgeOpen source target e) = ⟨interiorMap source target e s, hm⟩ := Subtype.ext he
  rw [pt,edgeCoordinate_interior]
  rfl
#print axioms actualClock_continuousOn
#print axioms actualClock_edge
end CT01NativeRealizedEdgeClock
