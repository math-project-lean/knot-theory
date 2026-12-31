import KnotHolonomy.Dots.Development.SphereIntegration.FrameRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.CompactExtension
import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity
import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalForm

/-! Newly reconstructed after workspace loss. These are the original smooth
su2 tangent forms on the actual complement and their compactly supported
subspace. Compact support is not singular-boundary admissibility. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- Genuine smooth evaluation on the unchanged native tangent bundle. -/
structure SmoothForm (K : Representative) where
  form : TangentMatrixForm (𝓡 3) (M := Complement K)
  mem_su2 : ∀ p u, form p u ∈ su2
  smooth : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => form z.proj z.2)

/-- Compactness of the original nonzero base locus, without identifying
unrelated native tangent fibers. -/
structure CompactForm (K : Representative) extends SmoothForm K where
  compactSupport : IsCompact (closure {p | form p ≠ 0})

/-- The actual cutoff reference is smooth; there is no flatness conclusion. -/
def reference (K : Representative) (omega : ℝ) : SmoothForm K where
  form := referenceConnection K omega
  mem_su2 := referenceConnection_mem_su2 K omega
  smooth := referenceConnection_contMDiff K omega

def SmoothForm.zero (K : Representative) : SmoothForm K where
  form := 0
  mem_su2 _ _ := su2.zero_mem
  smooth := contMDiff_const

def SmoothForm.add {K : Representative} (A B : SmoothForm K) : SmoothForm K where
  form := A.form + B.form
  mem_su2 p u := su2.add_mem (A.mem_su2 p u) (B.mem_su2 p u)
  smooth := A.smooth.add B.smooth

def SmoothForm.smul {K : Representative} (r : ℝ) (A : SmoothForm K) : SmoothForm K where
  form := r • A.form
  mem_su2 p u := su2.smul_mem r (A.mem_su2 p u)
  smooth := by
    change ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => r • A.form z.proj z.2)
    have hr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
        (fun _ : TangentBundle (𝓡 3) (Complement K) => r) := contMDiff_const
    exact hr.smul A.smooth

def CompactForm.zero (K : Representative) : CompactForm K where
  toSmoothForm := SmoothForm.zero K
  compactSupport := by simp [SmoothForm.zero]

def CompactForm.smul {K : Representative} (r : ℝ) (a : CompactForm K) : CompactForm K where
  toSmoothForm := a.toSmoothForm.smul r
  compactSupport := by
    apply a.compactSupport.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro p hp hz
    apply hp
    apply ContinuousLinearMap.ext
    intro u
    change r • a.form p u = 0
    simp only [hz, zero_apply, smul_zero]

def CompactForm.add {K : Representative} (a b : CompactForm K) : CompactForm K where
  toSmoothForm := a.toSmoothForm.add b.toSmoothForm
  compactSupport := by
    apply (a.compactSupport.union b.compactSupport).of_isClosed_subset isClosed_closure
    rw [← closure_union]
    apply closure_mono
    intro p hp
    by_cases ha : a.form p = 0
    · right
      intro hb
      exact hp (by simp [SmoothForm.add, ha, hb])
    · exact Or.inl ha

/-- The bundled carrier retains the original actual form faithfully. -/
theorem SmoothForm.ext_form {K : Representative} {A B : SmoothForm K}
    (h : A.form = B.form) : A = B := by
  cases A
  cases B
  cases h
  rfl

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
