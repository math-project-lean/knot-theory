import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactCutoff
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
variable {M : Type*} [TopologicalSpace M] (A : NativeAtlasData M)
theorem local_positive_all_lifts (p : M) :
    ∃ (i : A.Chart) (b : A.Model → ℝ) (U : Set M), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ A.domain i ∧ (∀ x, 0 ≤ b x) ∧ IsOpen U ∧ p ∈ U ∧
      U ⊆ A.projection i '' A.domain i ∧
      ∀ y ∈ A.domain i, A.projection i y ∈ U → 0 < b y := by
  classical
  obtain ⟨i,x,hx,hp⟩ := A.covers p
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  let O : Set A.Model := Set.range (fun g => A.deck i g x)
  have hO : IsCompact O := (Set.finite_range _).isCompact
  have hOU : O ⊆ A.domain i := by rintro _ ⟨g,rfl⟩; exact A.deck_mem i g x hx
  obtain ⟨B,hB,hBc,hBs,hB1⟩ := GC01.compactSmoothCutoff hO (A.domain_open i) hOU
  let b := fun y => (B y)^2
  have hopen (g : ZMod (A.order i)) : IsOpen {y | y ∈ A.domain i ∧ 0 < B (A.deck i g y)} := by
    exact (hB.continuous.comp_continuousOn (A.deck_smooth i g).continuousOn).isOpen_inter_preimage (A.domain_open i) isOpen_Ioi
  let V : Set A.Model := ⋂ g, {y | y ∈ A.domain i ∧ 0 < B (A.deck i g y)}
  have hV : IsOpen V := isOpen_iInter_of_finite hopen
  have hVU : V ⊆ A.domain i := fun y hy => (Set.mem_iInter.mp hy 0).1
  have hxV : x ∈ V := by
    apply Set.mem_iInter.mpr; intro g
    exact ⟨hx,by rw [hB1 _ ⟨g,rfl⟩]; norm_num⟩
  have hsb : tsupport b ⊆ tsupport B := by
    apply closure_mono; intro y hy; by_contra h
    exact hy (by change (B y)^2 = 0; rw [show B y = 0 from not_not.mp h]; norm_num)
  refine ⟨i,b,A.projection i '' V,hB.pow 2,hBc.of_isClosed_subset isClosed_closure hsb,hsb.trans hBs,fun _ => sq_nonneg _,A.projection_open i V hV hVU,
    ⟨x,hxV,hp⟩,Set.image_mono hVU,?_⟩
  · intro y hy hpy
    obtain ⟨z,hz,he⟩ := hpy
    obtain ⟨g,hg⟩ := (A.projection_fibres i z y (hVU hz) hy).mp he
    have hb := (Set.mem_iInter.mp hz g).2
    rw [hg] at hb
    exact sq_pos_of_pos hb
structure CompactChartPatch where
  i : A.Chart
  b : A.Model → ℝ
  U : Set M
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  supp : tsupport b ⊆ A.domain i
  nonneg : ∀ x, 0 ≤ b x
  isOpen : IsOpen U
  represented : U ⊆ A.projection i '' A.domain i
  positive : ∀ y ∈ A.domain i, A.projection i y ∈ U → 0 < b y

theorem compact_positive_all_lifts {S : Set M} (hS : IsCompact S) :
    ∃ (J : Finset S) (P : S → CompactChartPatch A), S ⊆ ⋃ j ∈ J, (P j).U := by
  classical
  have hlocal (p : S) : ∃ P : CompactChartPatch A, p.val ∈ P.U := by
    obtain ⟨i,b,U,hs,hc,ht,hn,ho,hp,hsub,hpos⟩ := local_positive_all_lifts A p
    exact ⟨⟨i,b,U,hs,hc,ht,hn,ho,hsub,hpos⟩,hp⟩
  choose P hP using hlocal
  obtain ⟨J,h⟩ := hS.elim_finite_subcover (fun p => (P p).U) (fun p => (P p).isOpen)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hP ⟨p,hp⟩⟩)
  exact ⟨J,P,h⟩
#print axioms compact_positive_all_lifts
#print axioms local_positive_all_lifts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
