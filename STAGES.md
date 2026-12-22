# Bell–CHSH proof plan · v0.1.0

Use Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and the V3.7 research action from C19Core 256162ba4119650411258c4776638458ad21a481, unchanged. Its infinite-lattice formulation uses two complex triples per site, six faces of weight two and twelve edges of weight one, χ₀ = κ = 19 and B = 1. Two initial layers, synchronous updates, no boundary or imposed background. Time is in update indices and the step is real. No fit, sampling model or simulation.

1. **Propagation.** Reuse the variation and unique evolution in C19Born at c930649f21c6e2b3b2f2c90aeff3a74fea681242. Prove equality of both fields in a shrinking region for every free history from locally equal data. Use the actual neighbors, including edges, and both time layers.
2. **Separation.** Allow the preparation to encode two local setting choices. Prove that changing a distant setting outside a detector's past cannot affect its local record. Keep both the current and previous layer available to each detector.
3. **CHSH.** Test arbitrary bounded local readings on the same ensemble for all four setting pairs. Include ties and losses in the denominator. Derive the exact bound before averaging, then test it against 2√2.
4. **Spin comparison.** Use the same pinned Born project's spin results with Pauli 4d6ca526f85882fa2899958dbd1c8ad18bd9f071. Compare two preparation directions with two analyzer directions. Check the distinction between a single-system intensity contrast and a two-detector correlation. The former cannot stand in for joint records.

Keep the restrictions of C19Born.Memory.equal_weights_no_wins and C19Born.no_universal_half. No exclusive outcome or distribution is inferred from a channel weight. Track the source preparation, axes and detector dependencies explicitly.
