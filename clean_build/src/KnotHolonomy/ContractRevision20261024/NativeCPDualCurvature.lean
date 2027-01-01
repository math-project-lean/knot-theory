import KnotHolonomy.ContractRevision20261024.NativeCPDualConnection
import KnotHolonomy.ContractRevision20261024.NativeComplexDualFramePairing
import KnotHolonomy.ContractRevision20261024.NativeCPDualCartan
import KnotHolonomy.ContractRevision20261024.NativeCovariantCartanLocality

/-!
The original CP curvature scalar of the actually constructed dual connection
is opposite to the original native reduced-line scalar, for the SAME S/C.
All four original canonical local extensions are retained in the conclusion.
Smooth bump replacements are used only inside their unchanged germs.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCPDualCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 CPDualCharacteristicNumbers
open NativeCPDualGeometry NativeCPDualConnection NativeCPDualCartan
open NativeComplexDualFramePairing NativeCovariantCartanLocality
open NativeCovariantLocalization

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

theorem canonicalCurvature_opposite (hC : C.Conditions) :
    ∀ p v w,
      curvatureScalar S C (canonicalGeometry S C) (canonicalConnection S C) p v w =
        -ASDCharacteristicNumbers.reducedCurvatureScalar S.bundle C.reducedLine
          C.lineReference p v w := by
  let := S.completion.surfaceT2
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  let := totalTopology S C
  let := (canonicalGeometry S C).fiberBundle
  let := (canonicalGeometry S C).complexBundle
  let := (canonicalGeometry S C).realBundle
  let := (canonicalGeometry S C).smoothBundle
  let := C.reducedLine.fiberBundle
  let := C.reducedLine.complexBundle
  let := C.reducedLine.realBundle
  let := C.reducedLine.smoothBundle
  let : CovariantDerivative.ContMDiffCovariantDerivative (canonicalConnection S C) ∞ :=
    canonicalConnection_smooth S C hC
  let : CovariantDerivative.ContMDiffCovariantDerivative C.lineReference ∞ := hC.line.1.1
  intro p v w
  let coord := ASDCharacteristicNumbers.reducedCoordinates S.bundle C.reducedLine p
  let X := FiberBundle.extend
    (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) v
  let Y := FiberBundle.extend
    (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) w
  let f : Section S := FiberBundle.extend Model coord.toContinuousLinearMap
  let s : ASDCharacteristicNumbers.ReducedSection S.bundle (R := S.normalReduction) :=
    FiberBundle.extend ℂ (coord.symm 1)
  obtain ⟨X', hX', hgX⟩ := exists_smooth_section_extend_germ (𝓡 2)
    (F := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) v
  obtain ⟨Y', hY', hgY⟩ := exists_smooth_section_extend_germ (𝓡 2)
    (F := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) w
  obtain ⟨f', hf', hgf⟩ := exists_smooth_section_extend_germ (𝓡 2)
    (F := Model) (V := Fiber S) coord.toContinuousLinearMap
  obtain ⟨s', hs', hgs⟩ := exists_smooth_section_extend_germ (𝓡 2)
    (F := ℂ) (V := NativeFiber S) (coord.symm 1)
  have hunit : (fun q => f q (s q)) =ᶠ[𝓝 p] (fun _ => (1 : ℂ)) :=
    extended_unit_pair_germ (E := NativeFiber S) p
  have hconst : (fun q => f' q (s' q)) =ᶠ[𝓝 p] (fun _ => (1 : ℂ)) := by
    filter_upwards [hgf, hgs, hunit] with q hfq hsq hq
    rw [hfq, hsq]
    exact hq
  have hcalc := curvature_pair_of_locally_constant S C hC (canonicalConnection S C)
    (canonicalConnection_smooth S C hC) (canonicalDualConnectionCondition S C hC)
    X' Y' hX' hY' f' s' hf' hs' p 1 hconst
  have hdf : cartan (𝓡 2) (canonicalConnection S C) X Y f p =
      cartan (𝓡 2) (canonicalConnection S C) X' Y' f' p := by
    apply cartan_eq_smooth_replacement (𝓡 2) (M := Completion.Surface d)
      (F := Model) (V := Fiber S) (canonicalConnection S C)
    · exact extend_eventually_mdifferentiable (𝓡 2) (F := Model)
        (V := Fiber S) coord.toContinuousLinearMap
    · exact hf'
    · exact hgf.mono fun q hq => hq.symm
    · exact hX'
    · exact hY'
    · exact hgX.mono fun q hq => hq.symm
    · exact hgY.mono fun q hq => hq.symm
  have hdn : cartan (𝓡 2) C.lineReference X Y s p =
      cartan (𝓡 2) C.lineReference X' Y' s' p := by
    apply cartan_eq_smooth_replacement (𝓡 2) (M := Completion.Surface d)
      (F := ℂ) (V := NativeFiber S) C.lineReference
    · exact extend_eventually_mdifferentiable (𝓡 2) (F := ℂ)
        (V := NativeFiber S) (coord.symm 1)
    · exact hs'
    · exact hgs.mono fun q hq => hq.symm
    · exact hX'
    · exact hY'
    · exact hgX.mono fun q hq => hq.symm
    · exact hgY.mono fun q hq => hq.symm
  have hfp : f' p = coord.toContinuousLinearMap := by
    simpa using hgf.self_of_nhds
  have hsp : s' p = coord.symm 1 := by
    simpa using hgs.self_of_nhds
  change (cartan (𝓡 2) (canonicalConnection S C) X Y f p) (coord.symm 1) =
    -coord (cartan (𝓡 2) C.lineReference X Y s p)
  change (cartan (𝓡 2) (canonicalConnection S C) X' Y' f' p) (s' p) =
    -f' p (cartan (𝓡 2) C.lineReference X' Y' s' p) at hcalc
  rw [← hdf, ← hdn, hfp, hsp] at hcalc
  exact hcalc

end KnotHolonomy.ContractRevision20261024.NativeCPDualCurvature
