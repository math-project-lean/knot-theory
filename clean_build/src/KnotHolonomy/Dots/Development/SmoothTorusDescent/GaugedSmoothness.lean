import KnotHolonomy.Dots.Development.SmoothTorusDescent.GaugedForm

/-! Smoothness of the actual transformed torus form on the genuine tangent
bundle, with the one-derivative regularity loss made explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold Bundle

namespace KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- Invert an existing actual periodic gauge pointwise. -/
def inversePeriodicGauge (g : PeriodicGauge) : PeriodicGauge :=
  ⟨fun p => (g.val p)⁻¹, fun p k => congrArg (fun h : SU2 => h⁻¹) (g.property p k)⟩

/-- Pointwise inversion commutes with the already constructed torus descent. -/
theorem gaugeOnTorus_inverse (g : PeriodicGauge) (q : TorusSource) :
    gaugeOnTorus (inversePeriodicGauge g) q = (gaugeOnTorus g q)⁻¹ := by
  obtain ⟨p, rfl⟩ := planeToTorus_surjective q
  rw [gaugeOnTorus_plane, gaugeOnTorus_plane]
  rfl

/-- The inverse descended gauge inherits regularity from the actual original gauge. -/
theorem gaugeOnTorus_inverseMatrix_contMDiff {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (g : PeriodicGauge) (hg : ContDiff ℝ n (fun p : Plane => (g.val p : Matrix2))) :
    ContMDiff torusModel 𝓘(ℝ, Matrix2) n
      (fun q : TorusSource => (((gaugeOnTorus g q)⁻¹ : SU2) : Matrix2)) := by
  have hi : ContDiff ℝ n (fun p : Plane => ((inversePeriodicGauge g).val p : Matrix2)) :=
    su2Inverse_contDiff g.val hg
  simpa only [gaugeOnTorus_inverse] using
    gaugeOnTorus_matrix_contMDiff_of_le hn (inversePeriodicGauge g) hi

/-- Smooth matrix multiplication on the actual tangent bundle is obtained from
the existing finite-dimensional coordinate theorem, not a new normed-ring assumption. -/
theorem tangentMatrix_mul_contMDiff {n : WithTop ℕ∞}
    {f h : TangentBundle torusModel TorusSource → Matrix2}
    (hf : ContMDiff torusModel.tangent 𝓘(ℝ, Matrix2) n f)
    (hh : ContMDiff torusModel.tangent 𝓘(ℝ, Matrix2) n h) :
    ContMDiff torusModel.tangent 𝓘(ℝ, Matrix2) n (fun u => f u * h u) := by
  have hm : ContDiff ℝ n (fun a : Matrix2 × Matrix2 => a.1 * a.2) :=
    matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd
  exact hm.contMDiff.comp (hf.prodMk_space hh)

/-- The actual matrix-valued manifold derivative is C^m on the actual tangent
bundle when the underlying function is C^n and m+1≤n. -/
theorem matrixVelocity_contMDiff {n m : WithTop ℕ∞} (f : TorusSource → Matrix2)
    (hf : ContMDiff torusModel 𝓘(ℝ, Matrix2) n f) (hmn : m + 1 ≤ n) :
    ContMDiff torusModel.tangent 𝓘(ℝ, Matrix2) m
      (fun u : TangentBundle torusModel TorusSource => mvfderiv torusModel f u.proj u.2) := by
  exact (contMDiff_snd_tangentBundle_modelSpace Matrix2 𝓘(ℝ, Matrix2) (n := m)).comp
    (hf.contMDiff_tangentMap hmn)

/-- Genuine finite-regularity smoothness of the transformed tangent form. -/
theorem gaugedTorusConnection_contMDiff_of_le {n m : WithTop ℕ∞} (hn : n ≤ ∞)
    (hmn : m + 1 ≤ n) (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ n (fun p : Plane => (g.val p : Matrix2))) :
    ContMDiff torusModel.tangent 𝓘(ℝ, Matrix2) m
      (fun u : TangentBundle torusModel TorusSource => gaugedTorusConnection omega v g u.proj u.2) := by
  have hm : m ≤ n := (le_add_of_nonneg_right (by simp : (0 : WithTop ℕ∞) ≤ 1)).trans hmn
  have hb : ContMDiff torusModel.tangent torusModel m
      (fun u : TangentBundle torusModel TorusSource => u.proj) := contMDiff_proj _
  have hG := gaugeOnTorus_matrix_contMDiff_of_le hn g hg
  have hGs := (hG.of_le hm).comp hb
  have hGi := ((gaugeOnTorus_inverseMatrix_contMDiff hn g hg).of_le hm).comp hb
  have hA := (torusConnection_contMDiff omega v).of_le (hm.trans hn)
  have hd := matrixVelocity_contMDiff _ hG hmn
  exact (tangentMatrix_mul_contMDiff (tangentMatrix_mul_contMDiff hGs hA) hGi).sub
    (tangentMatrix_mul_contMDiff hd hGi)

/-- A C² periodic gauge produces an actual C¹ transformed torus one-form. -/
theorem gaugedTorusConnection_contMDiff_one (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ 2 (fun p : Plane => (g.val p : Matrix2))) :
    ContMDiff torusModel.tangent 𝓘(ℝ, Matrix2) 1
      (fun u : TangentBundle torusModel TorusSource => gaugedTorusConnection omega v g u.proj u.2) :=
  gaugedTorusConnection_contMDiff_of_le (by simp) (by norm_num) omega v g hg

/-- A smooth periodic gauge produces a genuinely smooth transformed torus one-form. -/
theorem gaugedTorusConnection_contMDiff (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ ∞ (fun p : Plane => (g.val p : Matrix2))) :
    ContMDiff torusModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle torusModel TorusSource => gaugedTorusConnection omega v g u.proj u.2) :=
  gaugedTorusConnection_contMDiff_of_le le_rfl (by simp) omega v g hg

end KnotHolonomy.Dots.Development.SmoothTorusDescent
