import P026TrivialityBallProjection

/-! Complete descent, puncture filling, straight-line transport and pullback
for a projection field on the literal original blown-up core. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
variable {K : Representative} (d : ImmersedDisk K)

theorem shell_puncture_boundary_inner (q : PuncturedSpace d)
    (hq : q.val ∈ originalPunctureClosed d) :
    ∃ s : UnitS3, innerSphereMap d s = q := by
  obtain ⟨u,hu,he⟩ := hq
  have hn : u ∉ Metric.ball 0 (punctureGeometry d).radius := by
    intro h
    exact q.property.2 ⟨u,h,he⟩
  have hs : u ∈ Metric.sphere 0 (punctureGeometry d).radius := by
    rw [Metric.mem_sphere]
    exact le_antisymm hu (not_lt.mp hn)
  have hqsp : q.val ∈ coordinateSphere (punctureGeometry d).chart
      (punctureGeometry d).radius := ⟨u,hs,he⟩
  rw [← range_coordinateSphereParameter (punctureGeometry d).chart
    (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball] at hqsp
  obtain ⟨s,hs⟩ := hqsp
  exact ⟨s,Subtype.ext ((innerSphereMap_val d s).trans hs)⟩

variable {Z : Type*} [TopologicalSpace Z]

theorem originalBlowdownDescend_inner (P : C(GlobalBlowup d,Z))
    (hex : ∀ (y : ActualDoublePoint d) (s t : BlowupSphere),
      P (globalExceptionalMap d y s) = P (globalExceptionalMap d y t))
    (c : Z) (hinner : ∀ s : UnitS3, P (Completion.innerBoundary d s).val = c)
    (s : UnitS3) : originalBlowdownDescend d P hex (innerSphereMap d s) = c := by
  have h := originalBlowdownDescend_read d P hex (Completion.innerBoundary d s).val
  change originalBlowdownDescend d P hex
    (globalBlowdownToShell d (globalInnerCollar d (s,globalCollarTimeZero d))) = _ at h
  rw [globalInnerCollar_zero_blowdown] at h
  exact h.trans (hinner s)

theorem originalBlowdownDescend_boundary (P : C(GlobalBlowup d,Z))
    (hex : ∀ (y : ActualDoublePoint d) (s t : BlowupSphere),
      P (globalExceptionalMap d y s) = P (globalExceptionalMap d y t))
    (c : Z) (hinner : ∀ s : UnitS3, P (Completion.innerBoundary d s).val = c)
    (q : PuncturedSpace d) (hq : q.val ∈ originalPunctureClosed d) :
    originalBlowdownDescend d P hex q = c := by
  obtain ⟨s,rfl⟩ := shell_puncture_boundary_inner d q hq
  exact originalBlowdownDescend_inner d P hex c hinner s

def originalCoreToFullBall : C(GlobalBlowup d,OriginalFullBall) :=
  ⟨fun q => originalShellToBall d (globalBlowdownToShell d q),
    ((continuous_subtype_val.comp (globalBlowdownToShell_continuous d)).subtype_mk _)⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The actual original core obtains a nonzero section by descending its
projection and filling its original puncture. This needs no global spine
or contractibility assumption on the original ordinary chart domains. -/
theorem originalProjection_nonzero (P : C(GlobalBlowup d,W →L[𝕜] W))
    (hP : ∀ q w, P q (P q w) = P q w)
    (c : W →L[𝕜] W)
    (hex : ∀ (y : ActualDoublePoint d) (s : BlowupSphere),
      P (globalExceptionalMap d y s) = c)
    (hinner : ∀ s : UnitS3, P (Completion.innerBoundary d s).val = c)
    (v : W) (hfixed : c v = v) (hv : v ≠ 0) :
    ∃ w : C(GlobalBlowup d,W), ∀ q, P q (w q) = w q ∧ w q ≠ 0 := by
  let hf := fun y s t => (hex y s).trans (hex y t).symm
  let Q := originalBlowdownDescend d P hf
  have hQ : ∀ q w, Q q (Q q w) = Q q w := by
    intro q w
    obtain ⟨a,rfl⟩ := globalBlowdownToShell_surjective d q
    simpa only [Q, originalBlowdownDescend_read] using hP a w
  let s0 : UnitS3 := unknotRepresentative 1
  have hc : ∀ w, c (c w) = c w := by
    intro w
    have h := hP (Completion.innerBoundary d s0).val w
    rw [hinner s0] at h
    exact h
  let hb := originalBlowdownDescend_boundary d P hf c hinner
  let R := originalPunctureFill d Q c hb
  have hR : ∀ q w, R q (R q w) = R q w := by
    intro q
    exact originalPunctureFill_property d Q c hb
      (fun A => ∀ w, A (A w) = A w) hQ hc q
  let base := originalShellToBall d (innerSphereMap d s0)
  have hbase : R base = c :=
    (originalPunctureFill_shell d Q c hb (innerSphereMap d s0)).trans
      (originalBlowdownDescend_inner d P hf c hinner s0)
  obtain ⟨w,hw⟩ := fullBallProjection_nonzero R hR base v
    (by rw [hbase]; exact hfixed) hv
  let u : C(GlobalBlowup d,W) := w.comp (originalCoreToFullBall d)
  refine ⟨u,fun q => ?_⟩
  have hr : R (originalCoreToFullBall d q) = P q :=
    (originalPunctureFill_shell d Q c hb (globalBlowdownToShell d q)).trans
      (originalBlowdownDescend_read d P hf q)
  have h := hw (originalCoreToFullBall d q)
  rw [hr] at h
  exact h

#print axioms shell_puncture_boundary_inner
#print axioms originalProjection_nonzero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
