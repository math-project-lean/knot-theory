import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingSmallCircle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19PeripheralHomology
noncomputable section
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

def positiveNormalClass : integralSingularHomology 1 PuncturedNormal :=
  integralSingularHomologyMap 1 positiveCircle positiveCircleClass

/-- This is actual integral singular H1, not an assumed numerical winding certificate. -/
theorem exists_positive_small_circle_homology (F : ℂ → ℂ) (hF0 : F 0=0)
    (A : ℂ ≃L[ℝ] ℂ) (hD : HasFDerivAt F A.toContinuousLinearMap 0)
    (hA : 0<normalDet A.toContinuousLinearMap) :
    ∃ δ>0, ∀ r, 0<r → r<δ →
      ∀ hc : Continuous (fun z : Circle => F (circleVector r z)),
      ∃ hn : ∀ z : Circle, F (circleVector r z)≠0,
        integralSingularHomologyMap 1 (nonlinearCircle F r hc hn) positiveCircleClass =
          positiveNormalClass := by
  obtain ⟨δ,hδ,hall⟩ := exists_positive_small_circle F hF0 A hD hA
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ hc
  obtain ⟨hn,hh⟩ := hall r hr hrδ hc
  refine ⟨hn,?_⟩
  exact congrArg (fun L => L positiveCircleClass) (integralSingularHomologyMap_homotopic 1 hh)

#print axioms exists_positive_small_circle_homology

def normalPhase : C(PuncturedNormal,Circle) where
  toFun z := ⟨z.val/(‖z.val‖:ℂ),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr z.property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div
      (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      (fun z => by exact_mod_cast (norm_ne_zero_iff.mpr z.property))

theorem normalPhase_positiveCircle : normalPhase.comp positiveCircle=ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (z:ℂ)/(‖(z:ℂ)‖:ℂ)=(z:ℂ)
  simp

def normalWinding (c : integralSingularHomology 1 PuncturedNormal) : ℤ :=
  circleH1CoordinatesZ (integralSingularHomologyMap 1 normalPhase c)

theorem normalWinding_positive : normalWinding positiveNormalClass=1 := by
  unfold normalWinding positiveNormalClass
  have h := integralSingularHomologyMap_comp 1 positiveCircle normalPhase
  rw [normalPhase_positiveCircle,integralSingularHomologyMap_id] at h
  have hc := congrArg (fun L => L positiveCircleClass) h
  change positiveCircleClass=integralSingularHomologyMap 1 normalPhase
    (integralSingularHomologyMap 1 positiveCircle positiveCircleClass) at hc
  rw [←hc]
  exact circleH1CoordinatesZ_positive

theorem exists_small_circle_winding_one (F : ℂ → ℂ) (hF0 : F 0=0)
    (A : ℂ ≃L[ℝ] ℂ) (hD : HasFDerivAt F A.toContinuousLinearMap 0)
    (hA : 0<normalDet A.toContinuousLinearMap) :
    ∃ δ>0, ∀ r, 0<r → r<δ →
      ∀ hc : Continuous (fun z : Circle => F (circleVector r z)),
      ∃ hn : ∀ z : Circle, F (circleVector r z)≠0,
        normalWinding (integralSingularHomologyMap 1 (nonlinearCircle F r hc hn) positiveCircleClass)=1 := by
  obtain ⟨δ,hδ,hall⟩ := exists_positive_small_circle_homology F hF0 A hD hA
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ hc
  obtain ⟨hn,hh⟩ := hall r hr hrδ hc
  refine ⟨hn,?_⟩
  rw [hh]
  exact normalWinding_positive

#print axioms normalWinding_positive
#print axioms exists_small_circle_winding_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
