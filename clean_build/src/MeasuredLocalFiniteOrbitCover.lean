import OriginalOpenLiftChartPass2
open Set Filter Topology UniformSpace Function
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w z
variable {M:Type u} {P:Type v} {Y:Type w} {C:Type z} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace C]
def ActualCompletedOrbitCover (n:ℕ) (deck:M→M) (ρ:M→M→ENNReal) (π:M→P) (j:Y→P) (e:Y→C) (δ:C→C→ENNReal):Prop:=
  let V:=π ⁻¹' range j
  IsOpen V ∧ ∃ F:V→Y,Continuous F ∧ IsOpenMap F ∧ Surjective F ∧
    (∀a:V,j (F a)=π a.val) ∧ Continuous (e ∘ F) ∧ IsOpenMap (e ∘ F) ∧
    range (e ∘ F)=range e ∧
    (∀a b:V,e (F a)=e (F b) ↔ ∃k:Fin n,a.val=deck^[k.val] b.val) ∧
    (∀center:Y,∃B:Set Y,IsOpen B ∧ center∈B ∧ IsOpen (F ⁻¹' B) ∧ IsOpen (e '' B) ∧
      ∀a∈F ⁻¹' B,∀b∈F ⁻¹' B,
       δ (e (F a)) (e (F b))=finiteDeckDistance n deck ρ a.val b.val ∧
       ∃k:Fin n,δ (e (F a)) (e (F b))=ρ a.val (deck^[k.val] b.val))

theorem genuineCompletedOrbitChart (n:ℕ) (hn:0<n) (deck:M→M) (ρ:M→M→ENNReal)
    (π:M→P) (pc:Continuous π) (po:IsOpenMap π) (ps:Surjective π)
    (fib:∀a b,π a=π b ↔ ∃k:Fin n,a=deck^[k.val] b)
    (j:Y→P) (je:IsOpenEmbedding j) (e:Y→C) (ee:IsOpenEmbedding e) (δ:C→C→ENNReal) (d:P→P→ENNReal)
    (pull:∀a b,d (π a) (π b)=finiteDeckDistance n deck ρ a b)
    (localD:∀center:Y,∃B:Set Y,IsOpen B ∧ center∈B ∧ ∀y∈B,∀z∈B,δ (e y) (e z)=d (j y) (j z)):
    ActualCompletedOrbitCover n deck ρ π j e δ:=by
  obtain ⟨op,F,cf,ofF,sur,post⟩:=openChartLiftSource π pc po ps j je
  refine ⟨op,F,cf,ofF,sur,post,ee.continuous.comp cf,ee.isOpenMap.comp ofF,?_,?_,?_⟩
  · ext q;constructor
    · rintro ⟨a,rfl⟩;exact ⟨F a,rfl⟩
    · rintro ⟨y,rfl⟩;rcases sur y with ⟨a,rfl⟩;exact ⟨a,rfl⟩
  · intro a b
    rw [←fib,←post a,←post b,je.injective.eq_iff,ee.injective.eq_iff]
  · intro center
    obtain ⟨B,oB,hB,loc⟩:=localD center
    refine ⟨B,oB,hB,oB.preimage cf,ee.isOpenMap _ oB,?_⟩
    intro a ha b hb
    have eq:δ (e (F a)) (e (F b))=finiteDeckDistance n deck ρ a.val b.val:=by
      rw [loc _ ha _ hb,post,post,pull]
    obtain ⟨k,hk⟩:=finiteDeckDistance_attained n hn deck ρ a.val b.val
    exact ⟨eq,k,eq.trans hk⟩
#print axioms genuineCompletedOrbitChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
