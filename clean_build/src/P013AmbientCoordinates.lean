import P013SmoothPrism

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013SmoothPrism

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M]
  {E F HY HM : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace HY] [TopologicalSpace HM]
  (I : ModelWithCorners ℝ E HY) (J : ModelWithCorners ℝ F HM)
  [ChartedSpace HY Y] [ChartedSpace HM M]

/-- Local smooth extensions of the actual inclusion and its coordinate
inverse. This is an intermediate interface, closed by the actual GC01 charts. -/
def LocalAmbientCoordinates (i : C(Y,M)) : Prop :=
  ∀ a : Y, ∃ (V : Set E) (U : Set M) (L : E → M) (R : M → E),
    IsOpen V ∧ extChartAt I a a ∈ V ∧ IsOpen U ∧ i a ∈ U ∧
    (∀ z ∈ V, ContMDiffAt 𝓘(ℝ,E) J ∞ L z) ∧
    (∀ m ∈ U, ContMDiffAt J 𝓘(ℝ,E) ∞ R m) ∧
    (∀ u : Y, u ∈ (extChartAt I a).source → extChartAt I a u ∈ V →
      L (extChartAt I a u) = i u) ∧
    (∀ u : Y, i u ∈ U → u ∈ (extChartAt I a).source ∧ R (i u) = extChartAt I a u)

/-- The original chart transition extended to one open Euclidean
neighbourhood, retaining both source membership and its exact value. -/
def ChartChangeExtensions : Prop :=
  ∀ (p q a : Y), a ∈ (extChartAt I p).source → a ∈ (extChartAt I q).source →
    ∃ (V : Set E) (T : E → E), IsOpen V ∧ extChartAt I p a ∈ V ∧
      (∀ z ∈ V, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ T z) ∧
      ∀ u : Y, u ∈ (extChartAt I p).source → extChartAt I p u ∈ V →
        u ∈ (extChartAt I q).source ∧ T (extChartAt I p u) = extChartAt I q u

/-- Compose genuine open coordinate extensions with the original ambient
homotopy. The resulting map agrees with the same closed prism, including
all boundary points and both time endpoints. -/
theorem chartPrismExtension_of_ambient
    (i : C(Y,M)) (hloc : LocalAmbientCoordinates I J i)
    (hchange : ChartChangeExtensions (Y:=Y) I)
    {X : Type} [TopologicalSpace X] (ι : C(X,Y)) (h : C(unitInterval × X,X))
    (A : M × ℝ → M) (U : Set (M × ℝ)) (hU : IsOpen U)
    (hUpt : ∀ q : unitInterval × X, (i (ι q.2),q.1.val) ∈ U)
    (hA : ContMDiffOn (J.prod 𝓘(ℝ,ℝ)) J ∞ A U)
    (hread : ∀ q : unitInterval × X, A (i (ι q.2),q.1.val) = i (ι (h q))) :
    ChartPrismExtension I ι h := by
  intro y t p hp
  let a := ι y
  let a' := ι (h (t,y))
  obtain ⟨V₀,U₀,L₀,R₀,hV₀,hv₀,hU₀,hu₀,hL₀,hR₀,hl₀,hr₀⟩ := hloc a
  obtain ⟨V₁,U₁,L₁,R₁,hV₁,hv₁,hU₁,hu₁,hL₁,hR₁,hl₁,hr₁⟩ := hloc a'
  have ha : a ∈ (extChartAt I a).source := by
    rw [extChartAt_source]
    exact mem_chart_source HY a
  obtain ⟨V,T,hV,hv,hT,hrT⟩ := hchange p a a hp ha
  let z₀ : E × ℝ := (extChartAt I p a,t.val)
  let Q : E × ℝ → M × ℝ := fun z => (L₀ (T z.1),z.2)
  let P : E × ℝ → M := A ∘ Q
  have ht₀ : T (extChartAt I p a) = extChartAt I a a := (hrT a hp hv).2
  have hq₀ : Q z₀ = (i a,t.val) := by
    change (L₀ (T (extChartAt I p a)),t.val) = _
    rw [ht₀,hl₀ a ha hv₀]
  have hp₀ : P z₀ = i a' := by
    change A (Q z₀) = _
    rw [hq₀]
    exact hread (t,y)
  have hqmem : Q z₀ ∈ U := by
    rw [hq₀]
    exact hUpt (t,y)
  have htV : T z₀.1 ∈ V₀ := by
    change T (extChartAt I p a) ∈ V₀
    rw [ht₀]
    exact hv₀
  have hTz (z : E × ℝ) (hz : z.1 ∈ V) :
      ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ (fun z : E × ℝ => T z.1) z :=
    (hT z.1 hz).comp z contDiffAt_fst.contMDiffAt
  have hQ (z : E × ℝ) (hz : z.1 ∈ V) (hz' : T z.1 ∈ V₀) :
      ContMDiffAt 𝓘(ℝ,E × ℝ) (J.prod 𝓘(ℝ,ℝ)) ∞ Q z :=
    ((hL₀ _ hz').comp z (hTz z hz)).prodMk contDiffAt_snd.contMDiffAt
  have hP (z : E × ℝ) (hz : z.1 ∈ V) (hz' : T z.1 ∈ V₀) (hzU : Q z ∈ U) :
      ContMDiffAt 𝓘(ℝ,E × ℝ) J ∞ P z :=
    ((hA (Q z) hzU).contMDiffAt (hU.mem_nhds hzU)).comp z (hQ z hz hz')
  let N : Set (E × ℝ) :=
    (Prod.fst ⁻¹' V) ∩ ((fun z : E × ℝ => T z.1) ⁻¹' V₀) ∩
      (Q ⁻¹' U) ∩ (P ⁻¹' U₁)
  have hn : N ∈ 𝓝 z₀ := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_) ?_
    · exact (hV.preimage continuous_fst).mem_nhds hv
    · exact (hTz z₀ hv).continuousAt (hV₀.mem_nhds htV)
    · exact (hQ z₀ hv htV).continuousAt (hU.mem_nhds hqmem)
    · exact (hP z₀ hv htV hqmem).continuousAt (hU₁.mem_nhds (by rw [hp₀]; exact hu₁))
  let V' := interior N
  refine ⟨a',V',R₁ ∘ P,isOpen_interior,mem_interior_iff_mem_nhds.mpr hn,?_,?_⟩
  · intro z hz
    have hzN := interior_subset hz
    exact (hR₁ _ hzN.2).comp z (hP z hzN.1.1.1 hzN.1.1.2 hzN.1.2)
  · intro q hq hqV
    have hqN := interior_subset hqV
    have htq := hrT (ι q.2) hq hqN.1.1.1
    have hlq : L₀ (T (extChartAt I p (ι q.2))) = i (ι q.2) := by
      rw [htq.2]
      exact hl₀ (ι q.2) htq.1 (by
        have hvq : T (extChartAt I p (ι q.2)) ∈ V₀ := hqN.1.1.2
        simpa only [htq.2] using hvq)
    have hqread : Q (extChartAt I p (ι q.2),q.1.val) = (i (ι q.2),q.1.val) := by
      change (L₀ (T (extChartAt I p (ι q.2))),q.1.val) = _
      rw [hlq]
    have hpread : P (extChartAt I p (ι q.2),q.1.val) = i (ι (h q)) := by
      change A (Q _) = _
      rw [hqread]
      exact hread q
    have hm : i (ι (h q)) ∈ U₁ := by
      rw [← hpread]
      exact hqN.2
    have hrq := hr₁ (ι (h q)) hm
    refine ⟨hrq.1,?_⟩
    change R₁ (P _) = _
    rw [hpread]
    exact hrq.2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013SmoothPrism
