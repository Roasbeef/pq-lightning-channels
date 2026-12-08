module github.com/roasbeef/pq-lightning-channels

go 1.27

require (
	github.com/btcsuite/btcd/shrincs v0.0.0-00010101000000-000000000000
	github.com/stretchr/testify v1.12.1
	pgregory.net/rapid v1.3.0
)

require go.yaml.in/yaml/v3 v3.0.5 // indirect

replace github.com/btcsuite/btcd/shrincs => github.com/Roasbeef/btcd/shrincs v0.0.0-20261207202751-fb1633bf72b1
