import Finite720RegularConnectors
import Outgoing714FiniteActualJoin
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem finite726_axis_chain_twoSided
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (A : Set M) (dense : Dense A) (W : Set M) (N : ℕ)
    (v : Fin (N+2) → M) (U : Fin (N+1) → Set M) (op : ∀ i,IsOpen (U i))
    (sub : ∀ i,U i⊆W) (L : Fin (N+1) → ℝ)
    (legs : ∀ i,ambientPathLength I G (U i) (v i.castSucc) (v i.succ) (L i))
    (ha : v 0∈A) (hb : v (Fin.last (N+1))∈A)
    (localApprox : ∀ i a b,a∈A → b∈A → ∀ l,ambientPathLength I G (U i) a b l →
      ∀ ε : ℝ,0<ε → ∃ j,ambientPathLength I G (U i∩A) a b j ∧ |j-l|<ε)
    (ε : ℝ) (he : 0<ε) :
    ∃ j,ambientPathLength I G (W∩A) (v 0) (v (Fin.last (N+1))) j ∧
      |j-(∑ i,L i)|<ε := by
  classical
  let δ := ε/(3*(N+1))
  have hn : (0:ℝ)<N+1 := by positivity
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨z,l,zgood,conn⟩ := finite720_regular_connectors I G pos cg A dense N v U op
    (fun i=>ambientPathLength_endpoints I (legs i)) δ hd
  have padded : ∀ i,ambientPathLength I G (U i) (z i.castSucc) (z i.succ)
      (l i.castSucc+L i+l i.succ) := fun i=>
    ambientPathLength.join (ambientPathLength.join (conn i).2.1 (legs i)) (conn i).2.2.1
  have ap := fun i=>localApprox i (z i.castSucc) (z i.succ)
    (zgood i.castSucc).1 (zgood i.succ).1 _ (padded i) δ hd
  choose j paths bounds using ap
  have joined := finite_actualLegs_join I G (W∩A) N (fun i=>z i.castSucc) (fun i=>z i.succ) j
    (fun i=>ambientPathLength_mono I (show U i∩A⊆W∩A from fun _ h=>⟨sub i h.1,h.2⟩) (paths i))
    (fun i=>by congr 1)
  have start : z (0 : Fin (N+2))=v 0 := (zgood 0).2.1 ha
  have stop : z (Fin.last (N+1))=v (Fin.last (N+1)) := (zgood _).2.1 hb
  have last : (Fin.last N).succ=Fin.last (N+1) := by ext; simp
  change ambientPathLength I G (W∩A) (z 0) (z (Fin.last N).succ) _ at joined
  rw [start,last,stop] at joined
  refine ⟨_,joined,?_⟩
  have each : ∀ i, |j i-L i|<3*δ := by
    intro i
    have h1 := (zgood i.castSucc).2.2.2
    have h2 := (zgood i.succ).2.2.2
    have n1 := (zgood i.castSucc).2.2.1
    have n2 := (zgood i.succ).2.2.1
    have h3 := abs_lt.mp (bounds i)
    apply abs_lt.mpr
    constructor <;> linarith
  have all : (∑ i,|j i-L i|)<∑ i : Fin (N+1),3*δ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>each i)
  have total : (∑ i : Fin (N+1),3*δ)=ε := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [δ]
    push_cast
    field_simp
  rw [total] at all
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt all
#print axioms finite726_axis_chain_twoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
