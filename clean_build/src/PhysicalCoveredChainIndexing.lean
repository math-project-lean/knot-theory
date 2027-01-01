import PhysicalCoveredJoinedChain
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
inductive PhysicalCoveredCons
    (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (U : ι → Set M) : M → M → ℝ → Prop
  | single (i : ι) {a b : M} {l : ℝ} (h : ambientPathLength I G (U i) a b l) :
      PhysicalCoveredCons G U a b l
  | cons (i : ι) {a b c : M} {l r : ℝ} (h : ambientPathLength I G (U i) a b l) :
      PhysicalCoveredCons G U b c r → PhysicalCoveredCons G U a c (l+r)
variable (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) (U : ι → Set M)
theorem physicalCoveredCons_append {a b c : M} {l r : ℝ}
    (h : PhysicalCoveredCons I G U a b l) (j : PhysicalCoveredCons I G U b c r) :
    PhysicalCoveredCons I G U a c (l+r) := by
  induction h with
  | single i h => exact .cons i h j
  | cons i h tail ih => simpa [add_assoc] using PhysicalCoveredCons.cons i h (ih j)

theorem physicalCoveredChain_toCons {a b : M} {l : ℝ} (h : PhysicalCoveredChain I G U a b l) :
    PhysicalCoveredCons I G U a b l := by
  induction h with
  | piece i h => exact .single i h
  | join _ _ ih jh => exact physicalCoveredCons_append I G U ih jh

theorem physicalCoveredChain_indexed {a b : M} {l : ℝ} (h : PhysicalCoveredChain I G U a b l) :
    ∃ (N : ℕ) (v : Fin (N+2) → M) (f : Fin (N+1) → ι) (L : Fin (N+1) → ℝ),
      v 0 = a ∧ v (Fin.last (N+1)) = b ∧
      (∀ i, ambientPathLength I G (U (f i)) (v i.castSucc) (v i.succ) (L i)) ∧ (∑ i,L i)=l := by
  have hc := physicalCoveredChain_toCons I G U h
  clear h
  induction hc with
  | @single i a b l path =>
    refine ⟨0,Fin.cases a (fun _ => b),fun _=>i,fun _=>l,rfl,rfl,?_,by simp⟩
    intro j
    have : j=0 := Fin.eq_zero j
    subst j
    exact path
  | @cons i a b c l r path tail ih =>
    obtain ⟨N,v,f,L,st,en,legs,sum⟩ := ih
    let w : Fin (N+1+2) → M := Fin.cases a v
    let ff : Fin (N+1+1) → ι := Fin.cases i f
    let LL : Fin (N+1+1) → ℝ := Fin.cases l L
    refine ⟨N+1,w,ff,LL,rfl,?_,?_,?_⟩
    · exact en
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · change ambientPathLength I G (U i) a (v 0) l
        rwa [st]
      · exact legs k
    · rw [Fin.sum_univ_succ]
      simpa [LL,sum]
#print axioms physicalCoveredChain_indexed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
