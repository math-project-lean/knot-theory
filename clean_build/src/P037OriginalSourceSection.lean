import P037OriginalNativeArrowGerms

/-! An original SOURCE section is defined only on its actual source chart
subfamily. In the full-axis A application this subfamily consists of retained
normal-cover charts. No values on auxiliary cap charts are inputs. -/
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
open Geometry.GG02 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : TopologicalSpace
      (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (β : ℝ)
  (D : Family x d n S hn β)
  (I : Type v) (index : I → Normalized809Index x d n S)

/-- Generic storage avoids expanding the complete original geometry while
Lean generates section projections. The specialization below fixes every law. -/
structure SourceSectionShape (Scalar One Two : Type*)
    (C0 : Scalar → Prop) (C1 : One → Prop) (C2 : Two → Prop) where
  scalar : Scalar
  one : One
  two : Two
  scalar_compatible : C0 scalar
  one_compatible : C1 one
  two_compatible : C2 two

/-- Only the specified original source charts carry input values. This is
ordinary native section equivariance within that source subfamily; it is
not a cap-extension or a copied-field compatibility hypothesis. -/
abbrev SourceSection := SourceSectionShape
  (I → E4 → AdjointModel)
  (I → E4 → E4 →L[ℝ] AdjointModel)
  (I → E4 → E4 [⋀^Fin 2]→L[ℝ] AdjointModel)
  (fun scalar => ∀ (i j : I) (A : Arrow x d n S hn β (index i) (index j)) y,
    y∈A.base.source → scalar j (A.base y)=D.E A y (scalar i y))
  (fun one => ∀ (i j : I) (A : Arrow x d n S hn β (index i) (index j)) y,
    y∈A.base.source → ∀ v,
      one j (A.base y) (fderiv ℝ A.base y v)=D.E A y (one i y v))
  (fun two => ∀ (i j : I) (A : Arrow x d n S hn β (index i) (index j)) y,
    y∈A.base.source → ∀ v : Fin 2 → E4,
      two j (A.base y) (fun k => fderiv ℝ A.base y (v k))=D.E A y (two i y v))

variable {x d n S hn β D I index} (s : SourceSection x d n S hn β D I index)

def pullScalar {i} (j : I) (A : Arrow x d n S hn β i (index j)) (y : E4) : AdjointModel :=
  (D.E A y).symm (s.scalar j (A.base y))

def pullOne {i} (j : I) (A : Arrow x d n S hn β i (index j)) (y : E4) : E4 →L[ℝ] AdjointModel :=
  (D.E A y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((s.one j (A.base y)).comp (fderiv ℝ A.base y))

def pullTwo {i} (j : I) (A : Arrow x d n S hn β i (index j)) (y : E4) :
    E4 [⋀^Fin 2]→L[ℝ] AdjointModel :=
  (D.E A y).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    ((s.two j (A.base y)).compContinuousLinearMap (fderiv ℝ A.base y))

/-- This retained subfamily has no cap index. Its actual domain and gauge
are those of the original retained949/retained809 construction. -/
abbrev RetainedIndex (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) :=
  Σ p : Completion.Surface d.disk, retained949Domain x d n S p

def retainedIndex (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (i : RetainedIndex x d n S) :
    Normalized809Index x d n S := .inr (.inr (.inl i))

abbrev RetainedSourceSection (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (β : ℝ)
    (D : Family x d n S hn β) :=
  SourceSection x d n S hn β D (RetainedIndex x d n S) (retainedIndex x d n S)

#print axioms pullScalar
#print axioms pullOne
#print axioms pullTwo
#print axioms retainedIndex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
