import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreRecovery

/-! Actual native C∞ regularity of the original physical scalar and covector
reconstructed from every element of the exact I01 full-chart core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreSmoothness
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development
open SingularAnalysis SU2HilbertTrace FixedCone GaugeGeometry SphereIntegration
open BoundaryI01Atlas BoundaryActualCore BoundaryActualCoreRecovery

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem chartForward_smoothOn (Y : Representative) (p : Complement Y) :
    ContMDiffOn (𝓡 3).tangent 𝓘(ℝ,E3) ∞ (chartForward Y p)
      ((fun z : TangentBundle (𝓡 3) (Complement Y) => z.proj) ⁻¹'
        (regularChart Y p).source) := by
  have ht := (regularChartPartial Y p).contMDiffOn_toFun.contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (regularChart Y p).open_source.uniqueMDiffOn
  have hs := (contMDiff_snd_tangentBundle_modelSpace E3 𝓘(ℝ,E3) (n := ∞)).comp_contMDiffOn ht
  apply hs.congr
  intro z hz
  change chartForward Y p z =
    (mfderivWithin (𝓡 3) 𝓘(ℝ,E3) (regularChart Y p) (regularChart Y p).source z.proj) z.2
  rw [mfderivWithin_of_isOpen (regularChart Y p).open_source hz]
  rfl

variable {S : ASDSetup.Raw.{u} d n omega} {hS : S.GeometryConditions} {side : Bool}

theorem physicalScalar_smooth (u : Core S hS side) :
    ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (physicalScalar u) := by
  intro p
  have hp : p ∈ (regularChart _ p).source := mem_chart_source E3 p
  have hc : ContMDiffOn 𝓘(ℝ,E3) 𝓘(ℝ,HilbertSU2) ∞
      (fun x : E3 => (u.val (.inr p) x).1) (regularChart _ p).target :=
    (regular_smooth u p).fst.contMDiffOn
  have hs := hc.comp (regularChartPartial _ p).contMDiffOn_toFun
    (fun _ h => (regularChart _ p).map_source h)
  apply (hs.contMDiffAt ((regularChart _ p).open_source.mem_nhds hp)).congr_of_eventuallyEq
  filter_upwards [(regularChart _ p).open_source.mem_nhds hp] with q hq
  exact physical_scalar_eq_chart u p q hq

theorem physicalCovector_evaluation_smooth (u : Core S hS side) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)) =>
        physicalCovector u z.proj z.2) := by
  intro z
  let p := z.proj
  let U : Set (TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side))) :=
    (fun w => w.proj) ⁻¹' (regularChart _ p).source
  have hproj : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun w : TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)) =>
        w.proj) := Bundle.contMDiff_proj (TangentSpace (𝓡 3))
  have hc : ContMDiffOn 𝓘(ℝ,E3) 𝓘(ℝ,E3 →L[ℝ] HilbertSU2) ∞
      (fun x : E3 => (u.val (.inr p) x).2) (regularChart _ p).target :=
    (regular_smooth u p).snd.contMDiffOn
  have hcoord : ContMDiffOn (𝓡 3).tangent 𝓘(ℝ,E3) ∞
      (fun w : TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)) =>
        regularChart _ p w.proj) U :=
    (regularChartPartial _ p).contMDiffOn_toFun.comp hproj.contMDiffOn (fun _ hw => hw)
  have hcoef : ContMDiffOn (𝓡 3).tangent 𝓘(ℝ,E3 →L[ℝ] HilbertSU2) ∞
      (fun w : TangentBundle (𝓡 3) (Complement (ASDGeometry.endKnot (K := K) side)) =>
        (u.val (.inr p) (regularChart _ p w.proj)).2) U :=
    hc.comp hcoord (fun _ hw => (regularChart _ p).map_source hw)
  have he := hcoef.clm_apply (chartForward_smoothOn (ASDGeometry.endKnot (K := K) side) p)
  have hU : IsOpen U := (regularChart _ p).open_source.preimage hproj.continuous
  have hz : z ∈ U := mem_chart_source E3 p
  apply (he.contMDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with w hw
  exact physical_covector_eq_chart u p w.proj hw w.2

def physical (u : Core S hS side) : SmoothExtended (ASDGeometry.endKnot (K := K) side) :=
  (⟨physicalScalar u, (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
      (physicalScalar_smooth u)⟩,
    ⟨physicalCovector u, tangentForm_section_contMDiff_of_evaluation (𝓡 3) _
      (physicalCovector_evaluation_smooth u)⟩)

@[simp] theorem physical_scalar (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    (physical u).1 p = physicalScalar u p := rfl

@[simp] theorem physical_covector (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    (physical u).2 p = physicalCovector u p := rfl

def physicalMap (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) :
    Core S hS side →ₗ[ℝ] SmoothExtended (ASDGeometry.endKnot (K := K) side) where
  toFun := physical
  map_add' u v := by
    apply Prod.ext
    · apply ContMDiffSection.ext
      intro p
      rfl
    · apply ContMDiffSection.ext
      intro p
      apply ContinuousLinearMap.ext
      intro w
      rfl
  map_smul' r u := by
    apply Prod.ext
    · apply ContMDiffSection.ext
      intro p
      rfl
    · apply ContMDiffSection.ext
      intro p
      apply ContinuousLinearMap.ext
      intro w
      rfl

#print axioms physical
#print axioms physicalMap

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreSmoothness
