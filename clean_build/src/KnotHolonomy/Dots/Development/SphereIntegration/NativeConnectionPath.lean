import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity
import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointDerivative
import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementRegularity

/-! Genuine jointly smooth paths of original complement connections and their constructed time derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- The actual product of real time with the original spatial tangent bundle. -/
abbrev nativePathEvaluationModel := 𝓘(ℝ, ℝ).prod (𝓡 3).tangent

/-- Original native matrix-form paths, with literal su2 range and joint smooth tangent evaluation. -/
abbrev NativeConnectionPath (K : Representative) :=
  {A : ℝ → TangentMatrixForm (𝓡 3) (M := Complement K) //
    (∀ t p u, A t p u ∈ su2) ∧
    ContMDiff nativePathEvaluationModel 𝓘(ℝ, Matrix2) ∞
      (fun q : ℝ × TangentBundle (𝓡 3) (Complement K) => A q.1 q.2.proj q.2.2)}

/-- Each genuine spatial slice is smooth on its original tangent bundle. -/
theorem nativeConnectionPath_slice_contMDiff (K : Representative) (A : NativeConnectionPath K) (t : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A.1 t z.proj z.2) :=
  A.2.2.comp (contMDiff_const.prodMk contMDiff_id)

/-- Time regularity follows from the literal joint evaluation, with the spatial tangent fixed. -/
theorem nativeConnectionPath_time_contDiff (K : Representative) (A : NativeConnectionPath K)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    ContDiff ℝ ∞ (fun t : ℝ => A.1 t p u) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞ (fun t : ℝ => A.1 t p u) :=
    A.2.2.comp (contMDiff_id.prodMk
      (contMDiff_const (c := (⟨p, u⟩ : TangentBundle (𝓡 3) (Complement K)))))
  exact contMDiff_iff_contDiff.mp h

/-- The derivative is constructed by ordinary real differentiation, never supplied as path data. -/
def nativePathTimeDerivative (K : Representative) (A : NativeConnectionPath K)
    (t : ℝ) (p : Complement K) : TangentSpace (𝓡 3) p →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap {
    toFun u := deriv (fun s : ℝ => A.1 s p u) t
    map_add' u v := by
      have hu := ((nativeConnectionPath_time_contDiff K A p u).differentiable (by simp) t).hasDerivAt
      have hv := ((nativeConnectionPath_time_contDiff K A p v).differentiable (by simp) t).hasDerivAt
      simpa only [map_add, Pi.add_def] using (hu.add hv).deriv
    map_smul' c u := by
      have hu := ((nativeConnectionPath_time_contDiff K A p u).differentiable (by simp) t).hasDerivAt
      simpa only [map_smul, RingHom.id_apply, Pi.smul_def] using (hu.const_smul c).deriv }

theorem nativePathTimeDerivative_apply (K : Representative) (A : NativeConnectionPath K)
    (t : ℝ) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    nativePathTimeDerivative K A t p u = deriv (fun s : ℝ => A.1 s p u) t := rfl

theorem nativePathTimeDerivative_hasDerivAt (K : Representative) (A : NativeConnectionPath K)
    (t : ℝ) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    HasDerivAt (fun s : ℝ => A.1 s p u) (nativePathTimeDerivative K A t p u) t :=
  ((nativeConnectionPath_time_contDiff K A p u).differentiable (by simp) t).hasDerivAt

theorem nativePathTimeDerivative_mem_su2 (K : Representative) (A : NativeConnectionPath K)
    (t : ℝ) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    nativePathTimeDerivative K A t p u ∈ su2 :=
  su2_fderiv_mem (fun s : ℝ => A.1 s p u) (fun s => A.2.1 s p u)
    ((nativeConnectionPath_time_contDiff K A p u).differentiable (by simp) t)

/-- Every original smooth su2 connection gives a genuine constant temporal family. -/
def nativeConnectionPath_const (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) : NativeConnectionPath K :=
  ⟨fun _ => A, fun _ => hA, hreg.comp contMDiff_snd⟩

theorem nativePathTimeDerivative_const (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (t : ℝ) (p : Complement K) :
    nativePathTimeDerivative K (nativeConnectionPath_const K A hA hreg) t p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  exact deriv_const t (A p u)

end KnotHolonomy.Dots.Development.SphereIntegration
