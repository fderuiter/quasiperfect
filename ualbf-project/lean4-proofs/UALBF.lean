-- UALBF: Universal Arithmetic Lower Bound Framework
-- Root import file for the Lean 4 proof library

-- Layer 0: Definitions
import UALBF.Attributes
import UALBF.Basic

-- Layer 1: Pure Mathematics (no QPN hypothesis)
import UALBF.Pure.ABCConjecture
import UALBF.Pure.Arithmetic
import UALBF.Pure.Cyclotomic
import UALBF.Pure.CyclotomicAlgebra
import UALBF.Pure.DiophantinePower
import UALBF.Pure.EulerProduct
import UALBF.Pure.Fixed64
import UALBF.Pure.MultiplicativeOrder
import UALBF.Pure.ProductMinimization
import UALBF.Pure.QuadraticObstruction
import UALBF.Pure.RationalBounds
import UALBF.Pure.ReflectivePrimitives
import UALBF.Pure.ReflectivePrimitivesSoundness
import UALBF.Pure.Zsigmondy

-- Layer 2: QPN Theory (requires IsQuasiperfect)
import UALBF.QPN.ABCBridge
import UALBF.QPN.AbundancyBound
import UALBF.QPN.AnalyticalLowerBound
import UALBF.QPN.BaselineLowerBound
import UALBF.QPN.BasicProperties
import UALBF.QPN.Coprime15Omega16Cert
import UALBF.QPN.Coprime3Omega9Cert
import UALBF.QPN.Div3Omega8Core
import UALBF.QPN.Div3Omega8Verifier
import UALBF.QPN.LargestPrimeFactor
import UALBF.QPN.MultiplicityBounds
import UALBF.QPN.Obstruction
import UALBF.QPN.PrasadSunitha
import UALBF.QPN.ReflectiveCertCore
import UALBF.QPN.ReflectiveCertSoundness
import UALBF.QPN.SigmaDiophantine
import UALBF.QPN.SigmaSmoothness139CertAssembly
import UALBF.QPN.SigmaSmoothness139Core
import UALBF.QPN.SigmaSmoothness139Verifier
import UALBF.QPN.SmallestPrimeBound
import UALBF.QPN.SmoothnessBound
import UALBF.QPN.SmoothnessStraddleCore
import UALBF.QPN.SmoothnessStraddleVerifier
import UALBF.QPN.TouchardQPN
import UALBF.QPN.Valuation
import UALBF.QPN.ValuationObstruction
import UALBF.QPN.ValuationOrderCert
import UALBF.QPN.ValuationOrderCore

-- Layer 3: Engine Verification
import UALBF.Engine.Bipartition
import UALBF.Engine.CyclotomicGraph
import UALBF.Engine.Obstruction
import UALBF.Engine.SearchMonad
import UALBF.Engine.SearchState
import UALBF.Engine.SieveSoundness
import UALBF.BloomFilter

-- FFI: C-linkage exports
import UALBF.FFI
import UALBF.Engine.Mod1155Bridge
import UALBF.Engine.Mod3Bridge
import UALBF.Engine.Mod5Bridge
import UALBF.Engine.TouchardBridge

-- Layer 4: Standalone Proof-Tree Certificate Verifier
import UALBF.Certificate.Bound10Cert
import UALBF.Certificate.Checker
import UALBF.Certificate.Core
import UALBF.Certificate.Schema
import UALBF.Certificate.Soundness
import UALBF.Certificate.Soundness.Context
import UALBF.Certificate.Soundness.LeafAbundancy
import UALBF.Certificate.Soundness.LeafModular
import UALBF.Certificate.Soundness.Leaves
import UALBF.Certificate.Soundness.Tree
import UALBF.Certificate.SoundnessTests
import UALBF.Certificate.StreamChecker
import UALBF.Certificate.WitnessCore
import UALBF.Certificate.WitnessSoundness
