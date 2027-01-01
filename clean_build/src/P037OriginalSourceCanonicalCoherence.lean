import P037OriginalSourceCanonicalField

/-! A closed cap-field construction on the actual union of native domains
that admit a lift into an original SOURCE chart. The domain is proved open,
the lift is constructed by choice, and all local readouts are independent
of that choice. Exact-band coverage is supplied by the actual geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable {D : Family x d n S hn β} {I : Type v}
  {index : I → Normalized809Index x d n S}
  {i k : Normalized809Index x d n S}

theorem sourceDomain_arrow (G : Arrow x d n S hn β i k) (y : E4)
    (hG : y∈G.base.source) (hy : y∈sourceDomain (hn:=hn) (β:=β) index i) :
    G.base y∈sourceDomain (hn:=hn) (β:=β) index k := by
  rcases hy with ⟨j,A,hA⟩
  exact ⟨j,relative G A,relative_mem G A y hG hA⟩

/-- The relative inverse coefficient is exactly covariant under the true
cap-to-cap coefficient. This is only groupoid algebra. -/
theorem inverseCoefficient_covariant (EG EA ER : ModelMap)
    (hcomp : EA=EG.trans ER) (v : AdjointModel) : ER.symm v=EG (EA.symm v) := by
  apply ER.injective
  rw [ER.apply_symm_apply]
  change v=(EG.trans ER) (EA.symm v)
  rw [←hcomp,EA.apply_symm_apply]

variable (s : SourceSection x d n S hn β D I index)
  (G : Arrow x d n S hn β i k) (y : E4)
  (hG : y∈G.base.source) (hy : y∈sourceDomain (hn:=hn) (β:=β) index i)

include hG hy in
theorem canonicalScalar_native_transition :
    canonicalScalar s k (G.base y)=D.E G y (canonicalScalar s i y) := by
  rcases hy with ⟨j,A,hA⟩
  rw [canonicalScalar_eqOn_fixed s j (relative G A) (relative_mem G A y hG hA),
    canonicalScalar_eqOn_fixed s j A hA]
  change (D.E (relative G A) (G.base y)).symm (s.scalar j ((relative G A).base (G.base y))) =
    D.E G y ((D.E A y).symm (s.scalar j (A.base y)))
  rw [relative_apply G A y hG]
  exact inverseCoefficient_covariant (D.E G y) (D.E A y) (D.E (relative G A) (G.base y))
    (relative_coefficient D G A y hG hA) _

include hG hy in
theorem canonicalOne_native_transition (v : E4) :
    canonicalOne s k (G.base y) (fderiv ℝ G.base y v)=D.E G y (canonicalOne s i y v) := by
  rcases hy with ⟨j,A,hA⟩
  rw [canonicalOne_eqOn_fixed s j (relative G A) (relative_mem G A y hG hA),
    canonicalOne_eqOn_fixed s j A hA]
  change (D.E (relative G A) (G.base y)).symm
    (s.one j ((relative G A).base (G.base y))
      (fderiv ℝ (relative G A).base (G.base y) (fderiv ℝ G.base y v))) =
    D.E G y ((D.E A y).symm (s.one j (A.base y) (fderiv ℝ A.base y v)))
  rw [relative_apply G A y hG,relative_derivative G A y hG hA]
  exact inverseCoefficient_covariant (D.E G y) (D.E A y) (D.E (relative G A) (G.base y))
    (relative_coefficient D G A y hG hA) _

include hG hy in
theorem canonicalTwo_native_transition (v : Fin 2 → E4) :
    canonicalTwo s k (G.base y) (fun t => fderiv ℝ G.base y (v t))=
      D.E G y (canonicalTwo s i y v) := by
  rcases hy with ⟨j,A,hA⟩
  rw [canonicalTwo_eqOn_fixed s j (relative G A) (relative_mem G A y hG hA),
    canonicalTwo_eqOn_fixed s j A hA]
  change (D.E (relative G A) (G.base y)).symm
    (s.two j ((relative G A).base (G.base y))
      (fun t => fderiv ℝ (relative G A).base (G.base y) (fderiv ℝ G.base y (v t)))) =
    D.E G y ((D.E A y).symm (s.two j (A.base y) (fun t => fderiv ℝ A.base y (v t))))
  rw [relative_apply G A y hG,relative_derivative G A y hG hA]
  exact inverseCoefficient_covariant (D.E G y) (D.E A y) (D.E (relative G A) (G.base y))
    (relative_coefficient D G A y hG hA) _

#print axioms sourceDomain_arrow
#print axioms canonicalScalar_native_transition
#print axioms canonicalOne_native_transition
#print axioms canonicalTwo_native_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
