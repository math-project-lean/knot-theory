import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD01
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Set Function CategoryTheory Manifold Convexity Filter
open scoped Topology ContDiff Manifold Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013SmoothPrism
open SC20Actual AD01Reentry1014

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H Y]

/-- An actual local coordinate extension on one open neighbourhood.
This is an intermediate geometric interface, not an added assumption in AD04.actual. -/
def ChartPrismExtension (ι : C(X,Y)) (h : C(unitInterval × X,X)) : Prop :=
  ∀ (y : X) (t : unitInterval) (p : Y), ι y ∈ (extChartAt I p).source →
    ∃ (p' : Y) (U : Set (E × ℝ)) (F : E × ℝ → E),
      IsOpen U ∧ (extChartAt I p (ι y),t.val) ∈ U ∧
      (∀ a ∈ U, ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ F a) ∧
      ∀ q : unitInterval × X,
        ι q.2 ∈ (extChartAt I p).source →
        (extChartAt I p (ι q.2),q.1.val) ∈ U →
        ι (h q) ∈ (extChartAt I p').source ∧
        F (extChartAt I p (ι q.2),q.1.val) = extChartAt I p' (ι (h q))

def pushedSimplex (ι : C(X,Y)) {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋k⦌)) :=
  (TopCat.toSSet.map (TopCat.ofHom ι)).app (Opposite.op ⦋k⦌) s

theorem pushedSimplex_apply (ι : C(X,Y)) {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋k⦌))
    (w : StdSimplex ℝ (Fin (k+1))) :
    TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋k⦌) (pushedSimplex ι s) w =
      ι (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋k⦌) s w) := by
  rfl

def localPrism (ι : C(X,Y)) (h : C(unitInterval × X,X)) {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋k⦌)) : C(Prism k,Y) :=
  ι.comp (h.comp ⟨fun q => (q.2,TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋k⦌) s q.1),
    continuous_snd.prodMk ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋k⦌) s).continuous.comp continuous_fst)⟩)

@[simp] theorem localPrism_apply (ι : C(X,Y)) (h : C(unitInterval × X,X)) {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋k⦌)) (w : Prism k) :
    localPrism ι h s w =
      ι (h (w.2,TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋k⦌) s w.1)) := rfl

/-- Compose the original smooth-simplex witness with one genuinely open
geometric extension. All closed-simplex faces and both time endpoints are included. -/
theorem smoothPrism_of_chartExtension (ι : C(X,Y)) (h : C(unitInterval × X,X))
    (he : ChartPrismExtension I ι h) {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋k⦌))
    (hs : hasSmoothNeighborhood I (Opposite.op ⦋k⦌) (pushedSimplex ι s)) :
    smoothPrismNeighborhood I (localPrism ι h s) := by
  intro z
  obtain ⟨p,V,hV,hz,hsrc,G,hG,hread⟩ := hs z.1
  let σ := TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋k⦌) s
  have hp : ι (σ z.1) ∈ (extChartAt I p).source := by
    exact hsrc z.1 hz
  obtain ⟨p',U,F,hU,hcenter,hF,hout⟩ := he (σ z.1) z.2 p hp
  let Q : ((Fin (k+1) → ℝ) × ℝ) → E × ℝ := fun a => (G a.1,a.2)
  let zc := prismCoordinates z
  have hGr : G (fun i => z.1.weights i) = extChartAt I p (ι (σ z.1)) := by
    exact hread z.1 hz
  have hQcenter : Q zc ∈ U := by
    change (G (fun i => z.1.weights i),z.2.val) ∈ U
    rw [hGr]
    exact hcenter
  have hQs (a : (Fin (k+1) → ℝ) × ℝ) (ha : a.1 ∈ V) :
      ContMDiffAt 𝓘(ℝ,(Fin (k+1) → ℝ) × ℝ) 𝓘(ℝ,E × ℝ) ∞ Q a := by
    apply contMDiffAt_iff_contDiffAt.mpr
    exact ((contMDiffAt_iff_contDiffAt.mp (hG a.1 ha)).comp a contDiffAt_fst).prodMk contDiffAt_snd
  let N : Set ((Fin (k+1) → ℝ) × ℝ) := Prod.fst ⁻¹' V ∩ Q ⁻¹' U
  have hN : N ∈ 𝓝 zc :=
    Filter.inter_mem ((hV.preimage continuous_fst).mem_nhds hz)
      ((hQs zc hz).continuousAt (hU.mem_nhds hQcenter))
  let W := interior N
  have hzW : zc ∈ W := mem_interior_iff_mem_nhds.mpr hN
  refine ⟨p',W,isOpen_interior,hzW,?_,F ∘ Q,?_,?_⟩
  · intro w hw
    have hwN := interior_subset hw
    have hsw : ι (σ w.1) ∈ (extChartAt I p).source := by
      exact hsrc w.1 hwN.1
    have hgw : G (fun i => w.1.weights i) = extChartAt I p (ι (σ w.1)) := by
      exact hread w.1 hwN.1
    have hUw : (extChartAt I p (ι (σ w.1)),w.2.val) ∈ U := by
      have hq := hwN.2
      change (G (fun i => w.1.weights i),w.2.val) ∈ U at hq
      simpa only [hgw] using hq
    exact (hout (w.2,σ w.1) hsw hUw).1
  · intro a ha
    have haN := interior_subset ha
    exact (hF (Q a) haN.2).comp a (hQs a haN.1)
  · intro w hw
    have hwN := interior_subset hw
    have hsw : ι (σ w.1) ∈ (extChartAt I p).source := by
      exact hsrc w.1 hwN.1
    have hgw : G (fun i => w.1.weights i) = extChartAt I p (ι (σ w.1)) := by
      exact hread w.1 hwN.1
    have hUw : (extChartAt I p (ι (σ w.1)),w.2.val) ∈ U := by
      have hq := hwN.2
      change (G (fun i => w.1.weights i),w.2.val) ∈ U at hq
      simpa only [hgw] using hq
    change F (G (fun i => w.1.weights i),w.2.val) = _
    rw [hgw]
    exact (hout (w.2,σ w.1) hsw hUw).2

#print axioms smoothPrism_of_chartExtension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013SmoothPrism
