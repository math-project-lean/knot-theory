import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingBounds
noncomputable section
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LocalAxisAvoidance
abbrev PuncturedBall (R : ℝ) := {z : ℂ // ‖z‖<R ∧ z≠0}

def ballMap (R : ℝ) (f : Circle → ℂ) (hc : Continuous f)
    (hs : ∀ z, ‖f z‖<R ∧ f z≠0) : C(Circle,PuncturedBall R) :=
  ⟨fun z => ⟨f z,hs z⟩,hc.subtype_mk _⟩

def ballHomotopy {R : ℝ} (f g : C(Circle,PuncturedBall R)) (H : unitInterval×Circle → ℂ)
    (hc : Continuous H) (hs : ∀ x, ‖H x‖<R ∧ H x≠0)
    (h0 : ∀ z, H (0,z)=(f z).val) (h1 : ∀ z, H (1,z)=(g z).val) : f.Homotopy g where
  toFun x := ⟨H x,hs x⟩
  continuous_toFun := hc.subtype_mk _
  map_zero_left z := Subtype.ext (h0 z)
  map_one_left z := Subtype.ext (h1 z)

def coefficientBallCircle (R : ℝ) (a : ℂ) (ha : a≠0) (haR : ‖a‖<R) :
    C(Circle,PuncturedBall R) := ballMap R (fun z => a*(z:ℂ))
      (continuous_const.mul continuous_subtype_val)
      (fun z => ⟨by simpa [norm_mul] using haR,mul_ne_zero ha (Circle.coe_ne_zero z)⟩)

def positiveBallCircle (R r : ℝ) (hr : 0<r) (hrR : r<R) : C(Circle,PuncturedBall R) :=
  coefficientBallCircle R (r:ℂ) (by exact_mod_cast ne_of_gt hr)
    (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hrR)

def boundedCoefficientHomotopy (R : ℝ) (a : ℂ) (ha : a≠0) (haR : ‖a‖<R)
    (r : ℝ) (hr : 0<r) (hrR : r<R) :
    (coefficientBallCircle R a ha haR).Homotopy (positiveBallCircle R r hr hrR) := by
  apply ballHomotopy _ _ (fun x => complexDiskArc a (r:ℂ) x.1*(x.2:ℂ))
  · exact ((complexDiskArc a (r:ℂ)).continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  · intro x
    have h := complexDiskArc_stays a (r:ℂ) R ha
      (by exact_mod_cast ne_of_gt hr) haR
      (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hrR) x.1
    exact ⟨by simpa [norm_mul] using h.1,mul_ne_zero h.2 (Circle.coe_ne_zero x.2)⟩
  · intro z
    change complexDiskArc a (r:ℂ) 0*(z:ℂ)=a*(z:ℂ)
    rw [(complexDiskArc a (r:ℂ)).source]
  · intro z
    change complexDiskArc a (r:ℂ) 1*(z:ℂ)=(r:ℂ)*(z:ℂ)
    rw [(complexDiskArc a (r:ℂ)).target]

#print axioms boundedCoefficientHomotopy

def linearBallCircle (R : ℝ) (A : ℂ ≃L[ℝ] ℂ) (r : ℝ) (hr : 0<r)
    (hAR : ‖A.toContinuousLinearMap‖*r<R) : C(Circle,PuncturedBall R) :=
  ballMap R (fun z => A (circleVector r z)) (A.continuous.comp (circleVector_continuous r))
    (fun z => ⟨(A.toContinuousLinearMap.le_opNorm (circleVector r z)).trans_lt
      (by simpa only [circleVector_norm r hr] using hAR),by
      intro hz
      exact circleVector_ne_zero r hr z (A.injective (hz.trans (map_zero A).symm))⟩)

def linearCoefficient (A : ℂ ≃L[ℝ] ℂ) (r : ℝ) : ℂ := r • A 1

theorem linearCoefficient_ne_zero (A : ℂ ≃L[ℝ] ℂ) (r : ℝ) (hr : 0<r) :
    linearCoefficient A r≠0 := by
  apply smul_ne_zero (ne_of_gt hr)
  intro h
  have h1 : (1:ℂ)=0 := A.injective (h.trans (map_zero A).symm)
  exact one_ne_zero h1

theorem linearCoefficient_norm_le (A : ℂ ≃L[ℝ] ℂ) (r : ℝ) (hr : 0<r) :
    ‖linearCoefficient A r‖≤‖A.toContinuousLinearMap‖*r := by
  have h : ‖A 1‖≤‖A.toContinuousLinearMap‖ := by simpa using A.toContinuousLinearMap.le_opNorm 1
  simpa only [linearCoefficient,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm] using
    mul_le_mul_of_nonneg_left h (le_of_lt hr)

def boundedColumnHomotopy (R : ℝ) (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0<normalDet A.toContinuousLinearMap) (r : ℝ) (hr : 0<r)
    (hAR : ‖A.toContinuousLinearMap‖*r<R) :
    (linearBallCircle R A r hr hAR).Homotopy
      (coefficientBallCircle R (linearCoefficient A r) (linearCoefficient_ne_zero A r hr)
        ((linearCoefficient_norm_le A r hr).trans_lt hAR)) := by
  apply ballHomotopy _ _ (fun x => linearStraightening A.toContinuousLinearMap x.1 (circleVector r x.2))
  · have ht : Continuous (fun x : unitInterval×Circle => (x.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun x : unitInterval×Circle => circleVector r x.2) :=
      (circleVector_continuous r).comp continuous_snd
    exact ((continuous_const.sub ht).smul (A.continuous.comp hv)).add
      (ht.smul (continuous_const.mul hv))
  · intro x
    refine ⟨?_,linearStraightening_nonzero A.toContinuousLinearMap hA x.1 x.1.property
      (circleVector r x.2) (circleVector_ne_zero r hr x.2)⟩
    have h := linearStraightening_norm_le A.toContinuousLinearMap x.1 x.1.property (circleVector r x.2)
    rw [circleVector_norm r hr] at h
    exact h.trans_lt hAR
  · intro z
    simp [linearStraightening,linearBallCircle,ballMap]
  · intro z
    simp [linearStraightening,coefficientBallCircle,ballMap,linearCoefficient,circleVector,
      Complex.real_smul,mul_assoc,mul_left_comm]

#print axioms boundedColumnHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
