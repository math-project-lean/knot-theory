import CanonicalIntrinsicDistanceGermPass2
open Filter Set Topology UniformSpace Function
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w
/-- Local metric geometry of the intrinsic distance germ; it is a genuine finite metric on
this actual completion neighborhood, without placing any global finiteness condition on A. -/
def LocalGermMetricLaws {X:Type u} (A:EMetricSpace X):letI:=A; Set (Completion X)→Prop:=
  letI:=A
  fun U=>
    (∀ p∈U,∀q∈U,originalDistanceGerm A p q≠⊤) ∧
    (∀ p∈U,∀q∈U,originalDistanceGerm A p q=0 ↔ p=q) ∧
    (∀ p∈U,∀q∈U,originalDistanceGerm A p q=originalDistanceGerm A q p) ∧
    (∀ p∈U,∀q∈U,∀r∈U,originalDistanceGerm A p r≤originalDistanceGerm A p q+originalDistanceGerm A q r)
theorem originalNeighborhoodGermMetric {X:Type u} {Y:Type v} {Z:Type w} [TopologicalSpace Y]
    (A:EMetricSpace X) (D:MetricSpace Z) (j:Y→Z) (ij:Injective j):
    letI:=A; ∀ (e:Y→Completion X), IsOpenEmbedding e →
     ∀ (B:Set Y), IsOpen B →
     (∀ y∈B,∀z∈B,FullCompletedDistanceReadback A (e y) (e z) (D.toEMetricSpace.edist (j y) (j z))) →
     IsOpen (e '' B) ∧ LocalGermMetricLaws A (e '' B) ∧
     (∀y∈B,∀z∈B,originalDistanceGerm A (e y) (e z)=D.toEMetricSpace.edist (j y) (j z)):=by
  letI:=A
  letI:=D
  intro e he B ob rd
  have eq:∀ y∈B,∀z∈B,originalDistanceGerm A (e y) (e z)=edist (j y) (j z):=fun y hy z hz=>originalGermIsActualDistance A _ _ _ (rd y hy z hz)
  refine ⟨he.isOpenMap _ ob,⟨?_,?_,?_,?_⟩,eq⟩
  · rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [eq _ hy _ hz]
    exact edist_ne_top _ _
  · rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [eq _ hy _ hz,edist_eq_zero]
    exact ⟨fun h=>congrArg e (ij h),fun h=>congrArg j (he.injective h)⟩
  · rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [eq _ hy _ hz,eq _ hz _ hy,edist_comm]
  · rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [eq _ hy _ ht,eq _ hy _ hz,eq _ hz _ ht]
    exact edist_triangle _ _ _
#print axioms originalNeighborhoodGermMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
