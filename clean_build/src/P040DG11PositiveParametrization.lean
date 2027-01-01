import P040DG11ChartReadback

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open Coefficient PD05 DG01 DG01.RationalCap
variable {W X E : Type} [TopologicalSpace W] [TopologicalSpace X] [T1Space X]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem relativeMap_congr_apply (k : ℕ) {A : Set W} {B : Set E}
    (f g : C(W,E)) (eq : f = g) (hf : MapsTo f A B) (hg : MapsTo g A B)
    (z : integralRelativeHomology k A) :
    integralRelativeHomologyMap k f hf z = integralRelativeHomologyMap k g hg z := by
  subst g
  rfl

/-- The literal centred coordinate of a local pair map is exactly its
physical chart normalization, including the retained target-point cast. -/
theorem physicalChart_map (k : ℕ) (e : OpenPartialHomeomorph X E)
    (p : X) (hp : p ∈ e.source) (A : Set W) (f : C(W,X))
    (inside : ∀ w, f w ∈ e.source) (hf : MapsTo f A ({p}ᶜ))
    (a : integralRelativeHomology k A) :
    physicalChartToZero k e p hp (integralRelativeHomologyMap k f hf a) =
    integralRelativeHomologyMap k
      (chartAfter (recenteredLocalChart e p) f (fun w => ⟨inside w,trivial⟩))
      (show MapsTo (chartAfter (recenteredLocalChart e p) f (fun w => ⟨inside w,trivial⟩)) A ({(0:E)}ᶜ) from by
        intro w hw he
        exact (hf hw) (e.injOn (inside w) hp (sub_eq_zero.mp he))) a := by
  let e0 := recenteredLocalChart e p
  have hp0 := recenteredLocalChart_mem e p hp
  have e00 := recenteredLocalChart_point e p
  let inside0 : ∀ w, f w ∈ e0.source := fun w => ⟨inside w,trivial⟩
  have map := localChart_map k e0 p hp0 A f inside0 hf a
  have cast := local_targetPoint_cast k A (chartAfter e0 f inside0) e00
    (chartAfter_avoids e0 p hp0 A f inside0 hf)
    (show MapsTo (chartAfter e0 f inside0) A ({(0:E)}ᶜ) from by
      intro w hw he
      exact (hf hw) (e.injOn (inside w) hp (sub_eq_zero.mp he))) a
  exact (congrArg (castLocal k e00) map).trans cast

/-- A genuine positive parametrization near zero maps the fixed integral
local class to the positive physical chart class. Global behaviour outside
the tested neighbourhood is removed by the original excision isomorphism. -/
theorem positive_parametrization_integral [T2Space X]
    (k : ℕ) (dimension : Module.finrank ℝ E = k)
    (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source)
    (f : C(E,X)) (hf : MapsTo f ({(0:E)}ᶜ) ({p}ᶜ))
    (U : Set E) (Uopen : IsOpen U) (zU : (0:E) ∈ U)
    (inside : ∀ v ∈ U, f v ∈ e.source)
    (L : E ≃L[ℝ] E) (positive : 0 < LinearMap.det L.toLinearMap)
    (coordinates : ∀ v ∈ U, e (f v) - e p = L v)
    (μ : integralLocalHomology k (0:E)) :
    integralRelativeHomologyMap k f hf μ =
      (actualPhysicalChartNormalizingIso k e p hp).inv.hom μ := by
  let J := integralLocalHomologyNeighborhoodIso k (0:E) U Uopen zU
  let a := J.inv.hom μ
  have ha : J.hom.hom a = μ := ConcreteCategory.congr_hom J.inv_hom_id μ
  let fU : C(U,X) := f.comp (singularSubspaceInclusion U)
  have hfU : MapsTo fU ({(⟨0,zU⟩ : U)}ᶜ) ({p}ᶜ) :=
    fun v hv => hf (fun h => hv (Subtype.ext h))
  have fin : ∀ v : U, fU v ∈ e.source := fun v => inside v v.property
  have fcomp := integralRelativeHomologyMap_comp k (singularSubspaceInclusion U) f
    (neighborhoodPointComplement_mapsTo (0:E) U zU) hf
  have inc : MapsTo (singularSubspaceInclusion U) ({(⟨0,zU⟩ : U)}ᶜ) ({(0:E)}ᶜ) :=
    neighborhoodPointComplement_mapsTo (0:E) U zU
  let e0 := recenteredLocalChart e p
  let q := chartAfter e0 fU (fun v => ⟨fin v,trivial⟩)
  have qavoid : MapsTo q ({(⟨0,zU⟩ : U)}ᶜ) ({(0:E)}ᶜ) := by
    intro v hv he
    exact (hfU hv) (e.injOn (fin v) hp (sub_eq_zero.mp he))
  have same : q = (L:C(E,E)).comp (singularSubspaceInclusion U) := by
    ext v
    exact coordinates v v.property
  have lincomp := integralRelativeHomologyMap_comp k (singularSubspaceInclusion U) (L:C(E,E))
    inc (linearPreservesPuncture L)
  have qeq : integralRelativeHomologyMap k q qavoid a = μ := by
    calc
      _ = integralRelativeHomologyMap k ((L:C(E,E)).comp (singularSubspaceInclusion U))
          ((linearPreservesPuncture L).comp inc) a :=
        relativeMap_congr_apply k q _ same qavoid _ a
      _ = integralRelativeHomologyMap k (L:C(E,E)) (linearPreservesPuncture L) (J.hom.hom a) :=
        LinearMap.congr_fun lincomp a
      _ = μ := by rw [positive_linear_local_degree L positive k dimension]; exact ha
  have source : integralRelativeHomologyMap k f hf μ = integralRelativeHomologyMap k fU hfU a := by
    rw [←ha]
    exact (LinearMap.congr_fun fcomp a).symm
  have norm : physicalChartToZero k e p hp (integralRelativeHomologyMap k f hf μ) = μ := by
    rw [source]
    exact (physicalChart_map k e p hp _ fU fin hfU a).trans qeq
  apply (actualPhysicalChartNormalizingIso k e p hp).toLinearEquiv.injective
  exact norm.trans (ConcreteCategory.congr_hom (actualPhysicalChartNormalizingIso k e p hp).inv_hom_id μ).symm

/-- The same positive parametrization on the original rational support
pair, with the exact retained integer-to-rational coefficient map. -/
theorem positive_parametrization_rational [T2Space X]
    (k : ℕ) (dimension : Module.finrank ℝ E = k)
    (chart : X → OpenPartialHomeomorph X E) (chart_mem : ∀ p, p ∈ (chart p).source)
    (p : X) (f : C(E,X)) (hf : MapsTo f ({(0:E)}ᶜ) ({p}ᶜ))
    (U : Set E) (Uopen : IsOpen U) (zU : (0:E) ∈ U)
    (inside : ∀ v ∈ U, f v ∈ (chart p).source)
    (L : E ≃L[ℝ] E) (positive : 0 < LinearMap.det L.toLinearMap)
    (coordinates : ∀ v ∈ U, chart p (f v) - chart p p = L v)
    (μ : integralLocalHomology k (0:E)) :
    supportMap coeff k ({(0:E)} : Set E) ({p} : Set X) f hf
      ((integerToRationalRelativeH ({(0:E)}ᶜ) k).hom μ) =
      primitivePointOrientation k μ chart chart_mem p := by
  have h := positive_parametrization_integral k dimension (chart p) p (chart_mem p)
    f hf U Uopen zU inside L positive coordinates μ
  exact (DG01.actual_integral_pair_map_readback f hf k μ).trans
    (congrArg (integerToRationalRelativeH ({p}ᶜ) k).hom h)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
