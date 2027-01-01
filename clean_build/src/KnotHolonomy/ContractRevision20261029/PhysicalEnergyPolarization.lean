import KnotHolonomy.FullContracts20261013.ASDClosedGraph

/-!
Quadratic variation of the literal physical Chern--Weil density on the
original completed complement. The pairing below uses the actual fiber
endomorphisms, the original tangent frame, and the original six complementary
pairs. Its symmetry follows from cyclicity of trace, without commuting the
endomorphisms or selecting a different frame.

These are pointwise identities for the original curvature tensors. They do
not construct a regularized physical connection or identify its four-dimensional
transgression with a characteristic reference or a prescribed boundary value.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013

namespace KnotHolonomy.ContractRevision20261029.PhysicalEnergyPolarization

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G)

/-- One of the six actual physical curvature endomorphisms in the original
tangent frame, packaged as a real-linear map of the curvature tensor. -/
def curvatureEndomorphismSlot (q : ASDGeometry.Complement G) (i : Fin 6) :
    ASDClosedGraph.TwoForm E →ₗ[ℝ] (E.Fiber q →ₗ[ℂ] E.Fiber q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact {
    toFun F := (ASDAdjoint.AdjointFiber.toEnd _
      (F q ![ASDGeometry.tangentFrame G q (ASDGeometry.pairFirst i),
        ASDGeometry.tangentFrame G q (ASDGeometry.pairSecond i)])).toLinearMap
    map_add' F H := by ext s; rfl
    map_smul' t F := by
      ext s
      change (t : ℂ) •
          (ASDAdjoint.AdjointFiber.toEnd _
            (F q ![ASDGeometry.tangentFrame G q (ASDGeometry.pairFirst i),
              ASDGeometry.tangentFrame G q (ASDGeometry.pairSecond i)])) s =
        t • (ASDAdjoint.AdjointFiber.toEnd _
          (F q ![ASDGeometry.tangentFrame G q (ASDGeometry.pairFirst i),
            ASDGeometry.tangentFrame G q (ASDGeometry.pairSecond i)])) s
      exact IsScalarTower.algebraMap_smul ℂ t _ }

private def realEndomorphismTrace (q : ASDGeometry.Complement G) :
    (E.Fiber q →ₗ[ℂ] E.Fiber q) →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((LinearMap.trace ℂ (E.Fiber q)).restrictScalars ℝ)

/-- The intrinsic degree-two/degree-two trace pairing on the same physical
bundle. The two negative 13 terms are retained by the original 31 convention. -/
def physicalTracePairing (q : ASDGeometry.Complement G) :
    ASDClosedGraph.TwoForm E →ₗ[ℝ] ASDClosedGraph.TwoForm E →ₗ[ℝ] ℝ :=
  ∑ i : Fin 6,
    ((LinearMap.mul ℝ (E.Fiber q →ₗ[ℂ] E.Fiber q)).compl₁₂
      (curvatureEndomorphismSlot E q i)
      (curvatureEndomorphismSlot E q (ASDGeometry.complementaryPair i))).compr₂
        (realEndomorphismTrace E q)

theorem physicalTracePairing_apply
    (F H : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    physicalTracePairing E q F H =
      (∑ i : Fin 6, LinearMap.trace ℂ (E.Fiber q)
        ((curvatureEndomorphismSlot E q i F).comp
          (curvatureEndomorphismSlot E q (ASDGeometry.complementaryPair i) H))).re := by
  simp [physicalTracePairing, realEndomorphismTrace, Module.End.mul_eq_comp]

private theorem complementaryPair_involutive :
    Function.Involutive ASDGeometry.complementaryPair := by
  intro i
  fin_cases i <;> rfl

/-- Symmetry is a theorem about the actual noncommutative fiber trace. -/
theorem physicalTracePairing_symm
    (F H : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    physicalTracePairing E q F H = physicalTracePairing E q H F := by
  rw [physicalTracePairing_apply, physicalTracePairing_apply]
  congr 1
  apply Finset.sum_bij (fun i _ => ASDGeometry.complementaryPair i)
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    exact complementaryPair_involutive.injective hij
  · intro j hj
    exact ⟨ASDGeometry.complementaryPair j, Finset.mem_univ _,
      complementaryPair_involutive j⟩
  · intro i hi
    rw [complementaryPair_involutive i]
    exact LinearMap.trace_comp_comm' _ _

/-- The quadratic diagonal is literally the original physical trace density. -/
theorem physicalTracePairing_self
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    physicalTracePairing E q F F = ASDClosedGraph.traceWedgeCoefficient E F q := by
  rw [physicalTracePairing_apply]
  rfl

/-- The mixed term has the SAME metric volume denominator as the existing
physical kappa density; no new measure or curvature value is introduced. -/
def mixedKappaDensity (g : ASDGeometry.Metric G)
    (F H : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) : ℝ :=
  physicalTracePairing E q F H /
    (8 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient G g q)

theorem mixedKappaDensity_symm (g : ASDGeometry.Metric G)
    (F H : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    mixedKappaDensity E g F H q = mixedKappaDensity E g H F q := by
  unfold mixedKappaDensity
  rw [physicalTracePairing_symm E F H q]

theorem mixedKappaDensity_self (g : ASDGeometry.Metric G)
    (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    mixedKappaDensity E g F F q = ASDClosedGraph.curvatureKappaDensity E g F q := by
  unfold mixedKappaDensity ASDClosedGraph.curvatureKappaDensity
  rw [physicalTracePairing_self]

/-- The actual density at a point depends on the curvature tensor at that
same point, so almost-everywhere geometric identities may be used directly. -/
theorem curvatureKappaDensity_congr_at (g : ASDGeometry.Metric G)
    (F H : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (h : F q = H q) :
    ASDClosedGraph.curvatureKappaDensity E g F q =
      ASDClosedGraph.curvatureKappaDensity E g H q := by
  simp only [ASDClosedGraph.curvatureKappaDensity, ASDClosedGraph.traceWedgeCoefficient, h]

/-- Exact physical quadratic variation, valid without an ASD or commuting
curvature assumption. In particular the cross coefficient is proved to be 2. -/
theorem curvatureKappaDensity_add_smul (g : ASDGeometry.Metric G)
    (F H : ASDClosedGraph.TwoForm E) (t : ℝ) (q : ASDGeometry.Complement G) :
    ASDClosedGraph.curvatureKappaDensity E g (F + t • H) q =
      ASDClosedGraph.curvatureKappaDensity E g F q +
        2 * t * mixedKappaDensity E g F H q +
        t ^ 2 * ASDClosedGraph.curvatureKappaDensity E g H q := by
  simp only [← mixedKappaDensity_self E g, mixedKappaDensity,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [physicalTracePairing_symm E H F q]
  ring

/-- The difference of the original physical densities is the actual mixed
pairing of the difference and sum of their curvature tensors. This is the
pointwise polarization used before geometric transgression and integration. -/
theorem curvatureKappaDensity_sub_eq_mixed (g : ASDGeometry.Metric G)
    (F₁ F₀ : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    ASDClosedGraph.curvatureKappaDensity E g F₁ q -
        ASDClosedGraph.curvatureKappaDensity E g F₀ q =
      mixedKappaDensity E g (F₁ - F₀) (F₁ + F₀) q := by
  simp only [← mixedKappaDensity_self E g, mixedKappaDensity,
    map_add, map_sub, LinearMap.sub_apply]
  rw [physicalTracePairing_symm E F₀ F₁ q]
  ring

#print axioms physicalTracePairing_symm
#print axioms curvatureKappaDensity_add_smul
#print axioms curvatureKappaDensity_sub_eq_mixed

end KnotHolonomy.ContractRevision20261029.PhysicalEnergyPolarization
end
